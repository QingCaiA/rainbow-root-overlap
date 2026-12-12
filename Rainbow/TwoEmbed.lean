import Rainbow.ForkDepth
import Rainbow.ClearDefs
import Rainbow.Graph

/-! Two prescribed images, then leaf deletion in the remaining forest.
At a new component root a single fresh spoke suffices. At each other
vertex the spoke may change anchor, even on consecutive tree edges. -/
namespace Rainbow.Defect
open Finset
variable {W V C : Type*} {S : Finset W} {a b u : W} {G : W → W → Prop}
  {c : V → V → C} {x y : V} {d : ℕ}

private def Fit (c : V → V → C) (G : W → W → Prop) (S : Finset W) (f : W → V) :=
  Set.InjOn f ↑S ∧
    ∀ i ∈ S, ∀ j ∈ S, G i j → ∀ v ∈ S, ∀ w ∈ S, G v w →
      c (f i) (f j) = c (f v) (f w) → (i=v ∧ j=w) ∨ (i=w ∧ j=v)

private lemma reduce {m n : ℕ} {v : V} (h : m ≤ n) (p : Reach c d x y n v) :
    Reach c d x y m v := by
  induction n,h using Nat.le_induction with
  | base => exact p
  | succ _ _ ih => exact ih (down p)

variable [DecidableEq W]

private lemma fresh_step (sc : ∀ x y, c x y = c y x)
    (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    {f g : W → V} (old : Fit c G S f) (same : ∀ i ∈ S, g i = f i)
    (unused : ∀ i ∈ S, g u ≠ f i)
    (safe : ∀ i ∈ S, G i u → ∀ j ∈ S, ∀ t ∈ S, c (f i) (g u) ≠ c (f j) (f t))
    (unique : ∀ i ∈ S, G i u → ∀ j ∈ S, G j u → c (f i) (g u) = c (f j) (g u) → i = j) :
    Fit c G (insert u S) g := by
  have edge (i) (hi : i ∈ insert u S) (j) (hj : j ∈ insert u S) (ij : G i j) :
      (i ∈ S ∧ j ∈ S ∧ c (g i) (g j) = c (f i) (f j)) ∨
      ∃ t ∈ S, G t u ∧ c (g i) (g j) = c (f t) (g u) ∧
        ((i=t ∧ j=u) ∨ (i=u ∧ j=t)) := by
    rcases mem_insert.mp hi with rfl|oi <;> rcases mem_insert.mp hj with rfl|oj
    · exact (loop _ ij).elim
    · exact .inr ⟨j,oj,sym _ _ ij,by rw [sc,same _ oj],.inr ⟨rfl,rfl⟩⟩
    · exact .inr ⟨i,oi,ij,by rw [same _ oi],.inl ⟨rfl,rfl⟩⟩
    exact .inl ⟨oi,oj,by rw [same _ oi,same _ oj]⟩
  constructor
  · intro i hi j hj eq
    rcases mem_insert.mp hi with rfl|oi <;> rcases mem_insert.mp hj with rfl|oj
    · rfl
    · exact (unused _ oj (eq.trans (same _ oj))).elim
    · exact (unused _ oi (eq.symm.trans (same _ oi))).elim
    rw [same _ oi,same _ oj] at eq
    exact old.1 oi oj eq
  intro i hi j hj ij v hv w hw vw eq
  rcases edge _ hi _ hj ij with ⟨oi,oj,e⟩|⟨s,hs,su,e,h⟩ <;>
    rcases edge _ hv _ hw vw with ⟨ov,ow,r⟩|⟨t,ht,tu,r,p⟩ <;> rw [e,r] at eq
  · exact old.2 _ oi _ oj ij _ ov _ ow vw eq
  · exact (safe _ ht tu _ oi _ oj eq.symm).elim
  · exact (safe _ hs su _ ov _ ow eq).elim
  have st := unique _ hs su _ ht tu eq
  subst t
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

private lemma next_point (ha : a ∈ S) (hb : b ∈ S)
    (sym : ∀ i j, G i j → G j i) (avoid : G u a → G u b → False)
    (one : ∀ i ∈ (S.erase a).erase b, ∀ j ∈ (S.erase a).erase b, G u i → G u j → i = j)
    {f : W → V} (fa : f a = x) (fb : f b = y) {m : ℕ} (le : m ≤ d+1)
    (depth : ∀ i ∈ (S.erase a).erase b, Reach c d x y (m+1) (f i))
    (supply : Supply c d x y) (F : Finset C) (cap : F.card ≤ d) :
    ∃ v, Reach c d x y m v ∧ (∃ h ∈ S, c (f h) v ∉ F) ∧
      (∀ i ∈ S, G i u → c (f i) v ∉ F) ∧
      (∀ i ∈ S, G i u → ∀ j ∈ S, G j u → c (f i) v = c (f j) v → i = j) := by
  have choose : ∃ h ∈ S, (f h = x ∨ f h = y) ∧
      ∀ i ∈ S, G i u → i = h ∨ i ∈ (S.erase a).erase b := by
    by_cases gb : G u b
    · refine ⟨b,hb,.inr fb,fun i hi g => or_iff_not_imp_left.mpr fun ib =>
        mem_erase.mpr ⟨ib,mem_erase.mpr ⟨?_,hi⟩⟩⟩
      rintro rfl
      exact avoid (sym _ _ g) gb
    refine ⟨a,ha,.inl fa,fun i hi g => or_iff_not_imp_left.mpr fun ia =>
      mem_erase.mpr ⟨?_,mem_erase.mpr ⟨ia,hi⟩⟩⟩
    rintro rfl
    exact gb (sym _ _ g)
  obtain ⟨h,hh,anchor,which⟩ := choose
  by_cases has : ∃ t ∈ (S.erase a).erase b, G u t
  · obtain ⟨t,ht,ut⟩ := has
    have cases' (i) (hi : i ∈ S) (g : G i u) : i = h ∨ i = t :=
      (which _ hi g).imp_right fun r => one _ r _ ht (sym _ _ g) ut
    obtain ⟨v,rv,_,diff,av,tv⟩ := (depth _ ht).2 _ anchor F cap
    refine ⟨v,rv,⟨h,hh,av⟩,?_,?_⟩
    · intro i hi g
      rcases cases' _ hi g with rfl|rfl
      · exact av
      exact tv
    intro i hi g j hj e eq
    rcases cases' _ hi g with rfl|rfl <;> rcases cases' _ hj e with rfl|rfl
    · rfl
    · exact (diff eq).elim
    · exact (diff eq.symm).elim
    rfl
  have only (i) (hi : i ∈ S) (g : G i u) : i = h :=
    (which _ hi g).resolve_right fun r => has ⟨i,r,sym _ _ g⟩
  obtain ⟨v,rv,av⟩ := supply _ anchor F cap
  refine ⟨v,reduce le rv,⟨h,hh,av⟩,?_,fun _ hi g _ hj e _ =>
    (only _ hi g).trans (only _ hj e).symm⟩
  intro i hi g
  rw [only _ hi g]
  exact av

variable [DecidableEq C]

private theorem grow (sc : ∀ x y, c x y = c y x)
    (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b)
    (avoid : ∀ x ∈ S, G x a → G x b → False)
    (thin : ThinRest G S a b) (xy : x ≠ y) (supply : Supply c d x y) (size : S.card^2 ≤ d) :
    ∃ f, Fit c G S f ∧ f a = x ∧ f b = y ∧
      ∀ i ∈ (S.erase a).erase b, Reach c d x y (d+1-S.card) (f i) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases ((S.erase a).erase b).eq_empty_or_nonempty with empty|nonempty
    · have eq : S = {a,b} := by
        refine Subset.antisymm ?_ (insert_subset ha (singleton_subset_iff.mpr hb))
        intro i hi
        by_contra bad
        simp only [mem_insert,mem_singleton,not_or] at bad
        have h := mem_erase.mpr ⟨bad.2,mem_erase.mpr ⟨bad.1,hi⟩⟩
        rw [empty] at h
        exact not_mem_empty _ h
      let f : W → V := fun i => if i = a then x else y
      refine ⟨f,⟨?_,?_⟩,by simp [f],by simp [f,ne.symm],?_⟩
      · intro i hi j hj e
        simp only [eq,mem_coe,mem_insert,mem_singleton] at hi hj
        rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all only
          [f,if_true,ne.symm,if_false,xy,xy.symm]
      · intro i hi j hj ij v hv w hw vw _
        simp only [eq,mem_insert,mem_singleton] at hi hj hv hw
        rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
          rcases hv with rfl|rfl <;> rcases hw with rfl|rfl <;> first
          | exact (loop _ ij).elim
          | exact (loop _ vw).elim
          | simp
      rw [empty]
      simp
    obtain ⟨u,hu,one⟩ := thin _ Subset.rfl nonempty
    obtain ⟨ub,g⟩ := mem_erase.mp hu
    obtain ⟨ua,us⟩ := mem_erase.mp g
    let T := S.erase u
    have sub : T ⊆ S := erase_subset ..
    have fresh : u ∉ T := not_mem_erase _ _
    have at' : a ∈ T := mem_erase.mpr ⟨ua.symm,ha⟩
    have bt : b ∈ T := mem_erase.mpr ⟨ub.symm,hb⟩
    have rest : (T.erase a).erase b ⊆ (S.erase a).erase b :=
      erase_subset_erase b (erase_subset_erase a sub)
    have card : T.card + 1 = S.card := card_erase_add_one us
    have old : T.card^2 ≤ d := (Nat.pow_le_pow_left (card_le_card sub) _).trans size
    obtain ⟨f,ok,fa,fb,depth⟩ := ih T (erase_ssubset us) at' bt
      (fun i hi => avoid i (sub hi)) (fun U h => thin U (h.trans rest)) old
    have pos : T.card ≤ d := by nlinarith
    have step : d+1-T.card = d+1-S.card+1 := by omega
    rw [step] at depth
    let F := (T ×ˢ T).image (fun e => c (f e.1) (f e.2))
    have cap : F.card ≤ d := card_image_le.trans (by rw [card_product,← sq];exact old)
    have mem (i) (hi : i ∈ T) (j) (hj : j ∈ T) : c (f i) (f j) ∈ F :=
      mem_image_of_mem (fun e => c (f e.1) (f e.2))
        (mem_product.mpr ⟨hi,hj⟩ : (i,j) ∈ T ×ˢ T)
    obtain ⟨v,rv,⟨h,hh,av⟩,safe,unique⟩ := next_point at' bt sym (avoid _ us)
      (fun _ hi _ hj => one _ (rest hi) _ (rest hj)) fa fb (by omega : d+1-S.card ≤ d+1)
      depth supply F cap
    let g := Function.update f u v
    have same (i) (hi : i ∈ T) : g i = f i :=
      Function.update_of_ne (show i ≠ u from fun e => fresh (e ▸ hi)) _ _
    have gu : g u = v := Function.update_self ..
    refine ⟨g,?_,(same _ at').trans fa,(same _ bt).trans fb,?_⟩
    · have eq : S = insert u T := (insert_erase us).symm
      rw [eq]
      apply fresh_step sc sym loop ok same
      · intro i hi e
        exact av (by rw [← gu,e];exact mem _ hh _ hi)
      · intro i hi e j hj t ht q
        rw [gu] at q
        exact safe _ hi e (q.symm ▸ mem _ hj _ ht)
      rw [gu]
      exact unique
    intro i hi
    by_cases e : i = u
    · rwa [e,gu]
    obtain ⟨ib,z⟩ := mem_erase.mp hi
    obtain ⟨ia,is'⟩ := mem_erase.mp z
    have it : i ∈ T := mem_erase.mpr ⟨e,is'⟩
    rw [same _ it]
    exact down (depth _ (mem_erase.mpr ⟨ib,mem_erase.mpr ⟨ia,it⟩⟩))

omit [DecidableEq C] in
theorem two_embed (sc : ∀ x y, c x y = c y x)
    (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b)
    (avoid : ∀ x ∈ S, G x a → G x b → False)
    (thin : ThinRest G S a b) (xy : x ≠ y) (supply : Supply c d x y) (size : S.card^2 ≤ d) :
    Graph.Copy c S G := by
  classical
  obtain ⟨f,h,_⟩ := grow sc sym loop ha hb ne avoid thin xy supply size
  exact ⟨f,h⟩

end Rainbow.Defect
