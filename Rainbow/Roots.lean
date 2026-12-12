import Rainbow.Branches

namespace Rainbow.Overlap
open Finset Graph Defect
variable {W : Type*} [DecidableEq W] {X T : Finset W}
  {G M : W → W → Prop} {r : W → ℕ} {a b x t : W}

/-- The final segment at a latest full vertex has precisely two elements. -/
structure Peak (G M : W → W → Prop) (r : W → ℕ) (X : Finset W) (t a b : W) : Prop where
  back : Back X G r M
  ha : a ∈ X
  hb : b ∈ X
  ne : a ≠ b
  order : r b ≤ r a
  marks : ∀ v ∈ X, M t v ↔ v = a ∨ v = b
  latest : ∀ y ∈ X, ∀ i ∈ X, ∀ j ∈ X, r y ≤ r i → r y ≤ r j →
    G y i → G y j → i ≠ j → r y ≤ r t

omit [DecidableEq W] in
lemma Peak.left (h : Peak G M r X t a b) (_hx : x ∈ X) (ex : ¬ M t x) :
    r x < r b :=
  h.back.finalSeg t b x ((h.marks _ h.hb).mpr (.inr rfl)) ex

variable [DecidableRel G]

/-- Local alternatives when the current row is full. -/
private lemma options (h : Peak G M r X t a b) (hx : x ∈ X) (ex : ¬ M t x)
    (sub : T ⊆ X) (outside : ∀ i ∈ T, ¬ M t i)
    (low : ∀ i ∈ T, r x ≤ r i) :
    ((insert a (insert b T)).filter (G x)).card ≤ 2 ∧
    (G x a → G x b → ¬ M x b) ∧
    (2 ≤ ((insert a (insert b T)).filter (G x)).card →
      (G x a ∨ G x b) ∧
      ∀ i ∈ T, G x i → (¬ M x b → G x a) ∧
        (G x b → M x b) ∧ ∀ j ∈ T, G x j → j = i) := by
  classical
  let D := insert a (insert b T)
  let F := D.filter (G x)
  have incl : D ⊆ X := insert_subset h.ha (insert_subset h.hb sub)
  have rb := (h.left hx ex).le
  have ra := rb.trans h.order
  have lo (i) (hi : i ∈ D) : r x ≤ r i := by
    rcases mem_insert.mp hi with rfl | hi
    · exact ra
    rcases mem_insert.mp hi with rfl | hi
    · exact rb
    exact low i hi
  have diff (i) (hi : i ∈ F) (j) (hj : j ∈ F) (ne : i ≠ j) := by
    obtain ⟨u,g⟩ := mem_filter.mp hi
    obtain ⟨v,e⟩ := mem_filter.mp hj
    exact (h.back.split _ hx _ (incl u) _ (incl v) (lo _ u) (lo _ v) g e ne).2
  have one : (F.filter (M x)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨u,g⟩ := mem_filter.mp hi
    obtain ⟨v,e⟩ := mem_filter.mp hj
    exact of_not_not fun d => (diff i u j v d).elim (fun z => z.2 e) (fun z => z.2 g)
  have two : (F.filter (fun v => ¬ M x v)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨u,g⟩ := mem_filter.mp hi
    obtain ⟨v,e⟩ := mem_filter.mp hj
    exact of_not_not fun d => (diff i u j v d).elim (fun z => g z.1) (fun z => e z.1)
  refine ⟨?_,?_,?_⟩
  · change F.card ≤ 2
    rw [← filter_card_add_filter_neg_card_eq_card (M x)]
    exact Nat.add_le_add one two
  · intro l e mb
    rcases (h.back.split _ hx _ h.ha _ h.hb ra rb l e h.ne).2 with k|k
    · exact k.2 mb
    exact not_lt_of_ge h.order (h.back.finalSeg _ _ _ mb k.2)
  intro large
  change 2 ≤ F.card at large
  obtain ⟨i,hi,j,hj,d⟩ := one_lt_card.mp (by omega : 1 < F.card)
  obtain ⟨u,g⟩ := mem_filter.mp hi
  obtain ⟨v,e⟩ := mem_filter.mp hj
  have xt := h.latest x hx _ (incl u) _ (incl v) (lo _ u) (lo _ v) g e d
  have hit (w) (hw : w ∈ D) (m : M x w) (gw : G x w) : G x a ∨ G x b := by
    rcases (h.marks _ (incl hw)).mp (h.back.nested _ _ _ xt m) with rfl|rfl
    · exact .inl gw
    exact .inr gw
  have cov := (diff i hi j hj d).elim (fun l => hit i u l.1 g) (fun l => hit j v l.1 e)
  refine ⟨cov,?_⟩
  intro y hy xy
  have un (w) (hw : w ∈ T) : ¬ M x w :=
    fun m => outside _ hw (h.back.nested _ _ _ xt m)
  have right : G x b → M x b := by
    intro xb
    have yb := ne_of_lt (h.left (sub hy) (outside _ hy))
    exact ((h.back.split x hx y (sub hy) b h.hb (low _ hy) rb xy xb
      (fun f => yb (congrArg r f))).2.resolve_left (fun l => un y hy l.1)).1
  refine ⟨fun no => cov.resolve_right (mt right no),right,?_⟩
  intro z hz xz
  exact of_not_not fun d' => (h.back.split x hx z (sub hz) y (sub hy) (low _ hz)
    (low _ hy) xz xy d').2.elim (fun l => un z hz l.1) (fun l => un y hy l.1)

private lemma end_pair (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (ne : a ≠ b) :
    twiceEdges G {a,b} ≤ 2 ∧ (2 ≤ twiceEdges G {a,b} → G a b) := by
  rw [edge_insert sym loop (by simp [ne] : a ∉ ({b} : Finset W))]
  have one : twiceEdges G {b} = 0 := by unfold twiceEdges; simp only [card_filter,sum_singleton,loop,if_false]
  rw [one,card_filter,sum_singleton]
  by_cases e : G a b <;> simp [e]

private theorem peel (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (h : Peak G M r X t a b) (sub : T ⊆ X) (outside : ∀ i ∈ T, ¬ M t i)
    (late : ∃ i ∈ T, r t ≤ r i) :
    twiceEdges G (insert a (insert b T)) ≤ 4*T.card ∧
    (4*T.card ≤ twiceEdges G (insert a (insert b T)) →
      G a b ∧ ∃ U, Branches G T a b U ∧ ∀ i ∈ U, ¬ M i b) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    obtain ⟨v,hv,rv⟩ := late
    obtain ⟨x,tx,lo⟩ := exists_min_image T r ⟨v,hv⟩
    let S := T.erase x
    have st : S ⊆ T := erase_subset ..
    have fresh : x ∉ S := not_mem_erase _ _
    have eq : insert x S = T := insert_erase tx
    have card : S.card+1 = T.card := card_erase_add_one tx
    have xa : x ≠ a := fun e => outside _ tx ((h.marks _ (sub tx)).mpr (.inl e))
    have xb : x ≠ b := fun e => outside _ tx ((h.marks _ (sub tx)).mpr (.inr e))
    have cur := edge_insert sym loop (show x ∉ insert a (insert b S) by simp [xa,xb,fresh])
    rw [insert_comm x a, insert_comm x b, eq] at cur
    have low (i) (hi : i ∈ S) := lo _ (st hi)
    obtain ⟨cap,no,get⟩ := options h (sub tx) (outside x tx) (st.trans sub)
      (fun i hi => outside _ (st hi)) low
    rcases S.eq_empty_or_nonempty with empty|ne
    · rw [empty] at cur cap eq card
      rw [card_empty] at card
      simp only [insert_empty_eq] at cur eq cap
      have vx : v = x := mem_singleton.mp (show v ∈ ({x} : Finset W) by rw [eq];exact hv)
      subst v
      have notBoth : G x a → G x b → False := fun e f =>
        no e f (h.back.nested _ _ _ rv ((h.marks b h.hb).mpr (.inr rfl)))
      have small : (({a,b} : Finset W).filter (G x)).card ≤ 1 := by
        apply card_le_one.mpr
        intro i hi j hj
        obtain ⟨i',g⟩ := mem_filter.mp hi
        obtain ⟨j',k⟩ := mem_filter.mp hj
        simp only [mem_insert,mem_singleton] at i' j'
        rcases i' with rfl|rfl <;> rcases j' with rfl|rfl
        · rfl
        · exact (notBoth g k).elim
        · exact (notBoth k g).elim
        rfl
      obtain ⟨bound,edge⟩ := end_pair sym loop h.ne
      refine ⟨by omega,fun high => ⟨edge (by omega),?_⟩⟩
      obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (({a,b} : Finset W).filter (G x)).card)
      have cov : G x a ∨ G x b := by
        obtain ⟨mi,g⟩ := mem_filter.mp hi
        simp only [mem_insert,mem_singleton] at mi
        rcases mi with rfl|rfl
        · exact .inl g
        exact .inr g
      rw [← eq]
      refine ⟨∅,⟨empty_subset _,by simp,by simp,by simpa using cov,?_,by simp,?_⟩,by simp⟩
      · intro i hi g k
        rw [mem_singleton.mp hi] at g k
        exact (notBoth g k).elim
      intro V u n
      obtain ⟨i,hi⟩ := n
      exact ⟨i,hi,fun j hj k hk _ _ =>
        (mem_singleton.mp (u hj)).trans (mem_singleton.mp (u hk)).symm⟩
    have late' : ∃ i ∈ S, r t ≤ r i := by
      by_cases d : v = x
      · subst v
        obtain ⟨i,hi⟩ := ne
        exact ⟨i,hi,rv.trans (low i hi)⟩
      exact ⟨v,mem_erase.mpr ⟨d,hv⟩,rv⟩
    obtain ⟨bound,rec⟩ := ih S (erase_ssubset tx) (st.trans sub)
      (fun _ hi => outside _ (st hi)) late'
    refine ⟨by omega,fun high => ?_⟩
    obtain ⟨edge,U,old,safe⟩ := rec (by omega)
    obtain ⟨cov,step⟩ := get (by omega)
    refine ⟨edge,?_⟩
    rw [← eq]
    exact extend_branches sym loop h.back old fresh safe low cov no step

private lemma two_marks (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (h : Peak G M r X t a b) (dense : 4*X.card ≤ twiceEdges G X + 8)
    (late : ∃ z ∈ X, z ∉ ({a,b} : Finset W) ∧ r t ≤ r z)
    (thin : Leaves G (X \ {a,b})) : RootCut G X := by
  let T := X \ {a,b}
  have sub : T ⊆ X := sdiff_subset
  have outside (i) (hi : i ∈ T) : ¬ M t i := by
    rw [h.marks _ (sub hi)]
    simpa only [mem_insert,mem_singleton] using (mem_sdiff.mp hi).2
  have eq : insert a (insert b T) = X := by
    ext i
    by_cases u : i = a
    · simp [u,h.ha]
    by_cases v : i = b
    · simp [v,h.hb]
    simp [T,u,v]
  have card := card_sdiff_add_card_eq_card
    (show ({a,b} : Finset W) ⊆ X from insert_subset h.ha (singleton_subset_iff.mpr h.hb))
  rw [card_pair h.ne] at card
  change T.card + 2 = X.card at card
  obtain ⟨z,hz,miss,le⟩ := late
  obtain ⟨ab,U,p,_⟩ := (peel sym loop h sub outside ⟨z,mem_sdiff.mpr ⟨hz,miss⟩,le⟩).2
    (by rw [eq];omega)
  have repl : (X.erase a).erase b = T := by
    ext
    simp [T]
    tauto
  refine ⟨a,h.ha,b,h.hb,ab,?_,U,?_⟩
  · unfold ThinRest
    rw [repl]
    exact thin
  rw [repl]
  exact p

theorem shape (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (size : 2 ≤ X.card) (dense : 4*X.card ≤ twiceEdges G X + 8)
    (p : Back X G r M) : Apex G X ∨ RootCut G X := by
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < X.card)
  rcases peak_cut sym loop p.toPattern size with forest|⟨t,Z,sub,acct,mark,late,latest⟩
  · exact .inl ⟨v,hv,fun T h => forest T (h.trans (erase_subset ..))⟩
  have lim := acct.width
  rw [inter_eq_right.mpr sub] at lim
  by_cases small : Z.card ≤ 1
  · rcases Z.eq_empty_or_nonempty with emp|⟨y,hy⟩
    · left
      have f := acct.rest
      rw [emp,sdiff_empty] at f
      exact ⟨v,hv,fun T h => f T (h.trans (erase_subset ..))⟩
    left
    refine ⟨y,sub hy,fun T h => acct.rest T (h.trans ?_)⟩
    intro i hi
    exact mem_sdiff.mpr ⟨(mem_erase.mp hi).2,fun e => (mem_erase.mp hi).1
      (card_le_one.mp small _ e _ hy)⟩
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp (by omega : Z.card = 2)
  obtain ⟨u,w,d,e,le⟩ : ∃ u w, u ≠ w ∧ Z = {u,w} ∧ r w ≤ r u := by
    rcases le_total (r b) (r a) with g|g
    · exact ⟨a,b,ne,eq,g⟩
    exact ⟨b,a,ne.symm,by rw [eq,pair_comm],g⟩
  rw [e] at sub mark late acct
  have pk : Peak G M r X t u w :=
    ⟨p,sub (by simp),sub (by simp),d,le,fun i hi => by
      rw [← mark i hi,mem_insert,mem_singleton],latest⟩
  exact .inr (two_marks sym loop pk dense late acct.rest)

end Rainbow.Overlap
