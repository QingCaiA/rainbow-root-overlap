import Rainbow.Blocks

/-! Keep the first fan fixed. In the second piece the joint is now the
cone point, over a path (false) or a star (true). -/
namespace Rainbow.Overlap.Variants
open Finset Graph Defect Joint Cone
open Example (V X A B side)

def arc (star : Bool) (x y : V) : Prop :=
  ((x.val = 0 ∨ x.val = 1) ∧ y.val = x.val+1) ∨
  ((x.val = 2 ∨ x.val = 6 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 7) ∧ y.val = 8) ∨
  (x.val < 3 ∧ y.val = 6) ∨ (3 ≤ x.val ∧ x.val < 6 ∧
    (if star then y = 7 else if x = 5 then y = 7 else y.val = x.val+1))

def G (s : Bool) (x y : V) := arc s x y ∨ arc s y x
noncomputable instance graphDec (s : Bool) : DecidableRel (G s) := by
  intro x y
  unfold G arc
  infer_instance

theorem sym (s : Bool) (x y : V) (g : G s x y) : G s y x := g.symm
theorem loop (s : Bool) : ∀ i, ¬ G s i i := by cases s <;> decide
theorem data (s : Bool) :
    twiceEdges (G s) X = 28 ∧ twiceEdges (G s) A = 14 ∧ twiceEdges (G s) B = 14 ∧
    (∀ i, Centre A (G s) i ↔ i = 6) ∧
    (∀ i, Centre B (G s) i ↔ i = 8 ∨ (s = true ∧ i = 7)) ∧
    (∀ x ∈ A.erase 8, ∀ y ∈ B.erase 8, ¬ G s x y) := by
  unfold Centre
  cases s <;> decide

private lemma thin (s : Bool) (T : Finset V)
    (h : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≤ y → x ≤ z → G s x y → G s x z → y = z) :
    Leaves (G s) T := by
  intro U sub ne
  obtain ⟨x,hx,lo⟩ := exists_min_image U id ne
  exact ⟨x,hx,fun i hi j hj => h _ (sub hx) _ (sub hi) _ (sub hj) (lo _ hi) (lo _ hj)⟩

theorem branches (s : Bool) : OverlapCut (G s) X := by
  let U : Finset V := {0,1,2}
  refine ⟨6,by decide,8,by decide,by cases s <;> decide,?_,
    ⟨2,by decide,by cases s <;> decide,by cases s <;> decide⟩,U,
    ⟨by decide,by decide,?_,?_,?_,?_,?_⟩⟩
  · exact thin s _ (by cases s <;> decide)
  · cases s <;> decide
  · cases s <;> decide
  · cases s <;> decide
  · cases s <;> decide
  exact thin s _ (by cases s <;> decide)

theorem back (s : Bool) : ∃ r M, Back X (G s) r M := by
  obtain ⟨a,ha,b,hb,e,f,_,p⟩ := branches s
  exact build_back (sym s) (loop s) (.inr ⟨a,ha,b,hb,e,f,p⟩)

theorem no_slot : ¬ ∃ s r, Slot X (G false) s r := by
  obtain ⟨_,na,nb,_⟩ := Example.parts
  obtain ⟨_,da,db,a,b,_⟩ := data false
  rintro ⟨s,r,p⟩
  rcases glue_slot (sym false) (loop false) p (A:=A) (B:=B) (c:=8)
      subset_union_left subset_union_right (by decide) (by decide) (by omega) (by omega)
      (by omega) (by omega) with h|⟨_,j,g,d⟩
  · exact (by decide : (8:V) ≠ 6) ((a _).mp h.1)
  exact d (((b j).mp g).resolve_right (by simp))

theorem linear : LinearGrowth (G false) X ∧ ∀ k : ℕ, 1 ≤ k → Graph.Universal X (G false) k (8*k) := by
  have h : ∀ k : ℕ, 1 ≤ k → Graph.Universal X (G false) k (8*k) := fun _ hk =>
    of_not_not fun fail => no_slot (together hk fail).2
  exact ⟨start_linear (loop false) h,h⟩

theorem slots : Slot X (G true) side Fin.val := by
  intro x _ y _ z _ a b h k e
  have f : ∀ x y z : V, G true x y → G true x z → x.val ≤ y.val → x.val ≤ z.val →
      (side x && side y) = (side x && side z) → y = z := by decide
  exact f x y z a b h k e

/-- The standard two-neighbours argument from Rainbow.Ordered, here using
the minimum numbered member of the cycle itself. -/
private lemma no_cycle {T : Finset V} (sub : T ⊆ X)
    (same : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x.val ≤ y.val → x.val ≤ z.val →
      (side x && side y) = (side x && side z)) : ¬ HasCycle (G true) T := by
  rintro ⟨l,f,p⟩
  obtain ⟨x,hx,lo⟩ := exists_min_image _ Fin.val
    (show ((range l).image f).Nonempty from
      ⟨f 0,mem_image_of_mem _ (mem_range.mpr (by have := p.1; omega))⟩)
  obtain ⟨a,b,d,ea,eb⟩ := p.two hx
  obtain ⟨ha,_,ga⟩ := p.arc ea
  obtain ⟨_,hb,gb⟩ := p.arc eb
  exact d (slots _ (sub (p.sub hx)) _ (sub (p.sub ha)) _ (sub (p.sub hb))
    (sym true _ _ ga) gb (lo _ ha) (lo _ hb)
    (same _ (p.sub hx) _ (p.sub ha) _ (p.sub hb) (lo _ ha) (lo _ hb)))

theorem ordered : OrderedSplit X (G true) := by
  let L := X.filter (fun x => x.val < 6)
  have sub : L ⊆ X := filter_subset ..
  have yes (x) (hx : x ∈ L) : side x = true := by
    have d := (mem_filter.mp hx).2
    simp only [side,decide_eq_true_eq]
    omega
  have late (x) (hx : x ∈ X \ L) : 6 ≤ x.val :=
    le_of_not_gt fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  refine ⟨L,sub,no_cycle sub ?_,no_cycle sdiff_subset ?_,?_⟩
  · intro x _ y hy z hz _ _
    rw [yes _ hy,yes _ hz]
  · intro x hx y _ z _ a b
    by_cases h : x.val = 8
    · have ey : y.val = 8 := le_antisymm (Nat.le_of_lt_succ y.isLt) (h ▸ a)
      have ez : z.val = 8 := le_antisymm (Nat.le_of_lt_succ z.isLt) (h ▸ b)
      rw [Fin.ext (ey.trans ez.symm)]
    have e : side x = false := by
      have := late _ hx
      simp only [side,decide_eq_false_iff_not]
      omega
    simp [e]
  intro T st ne
  obtain ⟨x,hx,lo⟩ := exists_min_image T Fin.val ne
  have inc : T ∪ (X \ L) ⊆ X := union_subset (st.trans sub) sdiff_subset
  have low (y) (hy : y ∈ T ∪ (X \ L)) : x.val ≤ y.val := by
    rcases mem_union.mp hy with a|a
    · exact lo y a
    exact (mem_filter.mp (st hx)).2.le.trans (late y a)
  have two (y) (hy : y ∈ T ∪ (X \ L)) (z) (hz : z ∈ T ∪ (X \ L))
      (a : (G true) x y) (b : (G true) x z) (e : side y = side z) : y = z :=
    slots x (sub (st hx)) y (inc hy) z (inc hz) a b (low y hy) (low z hz) (by rw [e])
  refine ⟨x,hx,?_,?_⟩
  · intro y hy z hz a b
    exact two y (mem_union_left _ hy) z (mem_union_left _ hz) a b
      ((yes _ (st hy)).trans (yes _ (st hz)).symm)
  intro a ha b hb d hd g h i
  have pigeon : side a = side b ∨ side a = side d ∨ side b = side d := by
    cases side a <;> cases side b <;> cases side d <;> simp
  exact pigeon.imp (two a ha b hb g h) (Or.imp (two a ha d hd g i) (two b hb d hd h i))

private def Tri (R : Finset V) (i j l : V) :=
  i ∈ R ∧ j ∈ R ∧ l ∈ R ∧ G true i j ∧ G true i l ∧ G true j l

private lemma beats {R : Finset V} {i j l : V} (f : Leaves (G true) R) (h : Tri R i j l) : False := by
  obtain ⟨a,b,c,d,e,g⟩ := h
  obtain ⟨x,hx,one⟩ := f {i,j,l} (insert_subset a (insert_subset b (singleton_subset_iff.mpr c)))
    ⟨i,by simp⟩
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · have q := one j (by simp) l (by simp) d e
    exact loop true _ (q ▸ g)
  · have q := one i (by simp) l (by simp) (sym true _ _ d) g
    exact loop true _ (q ▸ e)
  have q := one i (by simp) j (by simp) (sym true _ _ e) (sym true _ _ g)
  exact loop true _ (q ▸ d)

set_option maxHeartbeats 800000 in
theorem unresolved_test : ¬ Positive (G true) X := by
  have one : ∀ i : V, Tri (X.erase i) 0 1 6 ∨ Tri (X.erase i) 3 7 8 := by
    unfold Tri
    decide
  have two : ∀ i j : V, i ≠ j →
      (∃ t ∈ X, G true t i ∧ G true t j) ∨
      Tri ((X.erase i).erase j) 0 1 6 ∨ Tri ((X.erase i).erase j) 1 2 6 ∨
      Tri ((X.erase i).erase j) 2 6 8 ∨ Tri ((X.erase i).erase j) 3 7 8 ∨
      Tri ((X.erase i).erase j) 4 7 8 ∨ Tri ((X.erase i).erase j) 5 7 8 := by
    unfold Tri
    decide
  rintro (⟨i,_,f⟩|⟨i,_,j,_,d,no,f⟩)
  · exact (one i).elim (beats f) (beats f)
  have l : Leaves (G true) ((X.erase i).erase j) := f
  rcases two i j d with ⟨t,ht,a,b⟩|h|h|h|h|h|h
  · exact no t ht a b
  all_goals exact beats l h

theorem remaining :
    Mixed (G true) A B 8 ∧ OverlapCut (G true) X ∧
    (∃ r M, Back X (G true) r M) ∧ OrderedSplit X (G true) ∧
    (∃ s r, Slot X (G true) s r) ∧ ¬ Positive (G true) X := by
  refine ⟨?_,branches true,back true,ordered,⟨_,_,slots⟩,unresolved_test⟩
  unfold Mixed Centre
  decide

end Rainbow.Overlap.Variants
