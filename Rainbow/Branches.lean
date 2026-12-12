import Rainbow.Reverse
import Rainbow.Bridge

/-! A union of components on just one side of the cut. -/
namespace Rainbow.Overlap
open Finset Graph Defect
variable {W : Type*} [DecidableEq W] {X T U : Finset W}
  {G M : W → W → Prop} {r : W → ℕ} {a b x : W}

structure Branches (G : W → W → Prop) (T : Finset W) (a b : W) (U : Finset W) : Prop where
  sub : U ⊆ T
  outside : (T \ U).Nonempty
  closed : ∀ i ∈ U, ∀ j ∈ T, G i j → j ∈ U
  cover : ∀ i ∈ T, G i a ∨ G i b
  joint : ∀ i ∈ T, G i a → G i b → i ∈ U
  side : ∀ i ∈ U, G i a
  forest : Leaves G (insert b U)

def RootCut (G : W → W → Prop) (X : Finset W) : Prop :=
  ∃ a ∈ X, ∃ b ∈ X, G a b ∧ ThinRest G X a b ∧
    ∃ U, Branches G ((X.erase a).erase b) a b U

private lemma insert_leaf (loop : ∀ i, ¬ G i i) (old : Leaves G T)
    (one : ∀ i ∈ T, ∀ j ∈ T, G x i → G x j → i = j) :
    Leaves G (insert x T) := by
  intro V sub ne
  by_cases h : x ∈ V
  · have incl (i) (hi : i ∈ V) (xi : G x i) : i ∈ T :=
      (mem_insert.mp (sub hi)).resolve_left fun e => loop x (e ▸ xi)
    exact ⟨x,h,fun i hi j hj xi xj => one i (incl i hi xi) j (incl j hj xj) xi xj⟩
  exact old _ (fun _ e => (mem_insert.mp (sub e)).resolve_left (fun q => h (q ▸ e))) ne

/-- A new common vertex starts a component. Otherwise the parent
decides the side and the absence of a mark propagates backwards. -/
theorem extend_branches (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (p : Back X G r M) (old : Branches G T a b U) (fresh : x ∉ T)
    (safe : ∀ i ∈ U, ¬ M i b)
    (low : ∀ i ∈ T, r x ≤ r i)
    (cover : G x a ∨ G x b)
    (unmarked : G x a → G x b → ¬ M x b)
    (step : ∀ i ∈ T, G x i → (¬ M x b → G x a) ∧
      (G x b → M x b) ∧ ∀ j ∈ T, G x j → j = i) :
    ∃ V, Branches G (insert x T) a b V ∧ ∀ i ∈ V, ¬ M i b := by
  have all : ∀ i ∈ insert x T, G i a ∨ G i b := by
    intro i hi
    rcases mem_insert.mp hi with rfl | h
    · exact cover
    exact old.cover _ h
  obtain ⟨u,hu⟩ := old.outside
  obtain ⟨tu,nu⟩ := mem_sdiff.mp hu
  by_cases add : (G x a ∧ G x b) ∨ ∃ i ∈ U, G x i
  · have hx : G x a ∧ ¬ M x b ∧ ∀ i ∈ T, G x i → i ∈ U := by
      rcases add with ⟨l,h⟩|⟨i,hi,e⟩
      · exact ⟨l,unmarked l h,fun i ti xi =>
          (unmarked l h ((step i ti xi).2.1 h)).elim⟩
      have notb : ¬ M x b := fun m => safe _ hi (p.nested _ _ _ (low _ (old.sub hi)) m)
      obtain ⟨left,_,one⟩ := step i (old.sub hi) e
      exact ⟨left notb,notb,fun j hj g => (one j hj g).symm ▸ hi⟩
    have next : Leaves G (insert b (insert x U)) := by
      rw [insert_comm]
      apply insert_leaf loop old.forest
      intro i hi j hj l h
      rcases mem_insert.mp hi with rfl|v <;> rcases mem_insert.mp hj with rfl|w
      · rfl
      · exact (hx.2.1 ((step _ (old.sub w) h).2.1 l)).elim
      · exact (hx.2.1 ((step _ (old.sub v) l).2.1 h)).elim
      exact (step _ (old.sub w) h).2.2 i (old.sub v) l
    refine ⟨insert x U,⟨insert_subset_insert x old.sub,?_,?_,all,?_,?_,next⟩,?_⟩
    · exact ⟨u,mem_sdiff.mpr ⟨mem_insert_of_mem tu,fun e =>
        (mem_insert.mp e).elim (fun eq => fresh (eq ▸ tu)) nu⟩⟩
    · intro i hi j hj e
      apply mem_insert.mpr
      rcases mem_insert.mp hj with rfl|tj
      · exact .inl rfl
      right
      rcases mem_insert.mp hi with rfl|v
      · exact hx.2.2 _ tj e
      exact old.closed _ v _ tj e
    · intro i hi l h
      exact mem_insert.mpr ((mem_insert.mp hi).imp_right (fun t => old.joint _ t l h))
    · intro i hi
      rcases mem_insert.mp hi with rfl|v
      · exact hx.1
      exact old.side _ v
    intro i hi
    rcases mem_insert.mp hi with rfl|v
    · exact hx.2.1
    exact safe _ v
  refine ⟨U,⟨old.sub.trans (subset_insert _ _),?_,?_,all,?_,old.side,old.forest⟩,safe⟩
  · exact ⟨u,mem_sdiff.mpr ⟨mem_insert_of_mem tu,nu⟩⟩
  · intro i hi j hj e
    rcases mem_insert.mp hj with rfl|t
    · exact (add (.inr ⟨_,hi,sym _ _ e⟩)).elim
    exact old.closed _ hi _ t e
  intro i hi l h
  rcases mem_insert.mp hi with rfl|t
  · exact (add (.inl ⟨l,h⟩)).elim
  exact old.joint _ t l h

end Rainbow.Overlap
