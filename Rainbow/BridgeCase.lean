import Rainbow.Classification

/-! At defect at most one a bridge in a graph admitting the nested pattern
must be pendant. A feedback vertex of the saturated side still works globally. -/
namespace Rainbow.Overlap
open Finset Graph Defect
variable {W : Type*} [DecidableEq W] {G M : W → W → Prop} {r : W → ℕ}
  {X A B : Finset W} {a b : W} [DecidableRel G]

private lemma half_cut (ha : a ∈ A) (sep : ∀ i ∈ A, ∀ j ∈ B, G i j → i = a ∧ j = b) :
    (∑ i ∈ A, ((A ∪ B).filter (G i)).card) ≤ twiceEdges G A + 1 := by
  have h (i) (hi : i ∈ A) :
      ((A ∪ B).filter (G i)).card ≤ (A.filter (G i)).card + (if i = a then 1 else 0) := by
    rw [filter_union]
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_left
    by_cases d : i = a
    · rw [if_pos d]
      apply card_le_one.mpr
      intro j hj k hk
      obtain ⟨u,g⟩ := mem_filter.mp hj
      obtain ⟨v,e⟩ := mem_filter.mp hk
      exact (sep _ hi _ u g).2.trans (sep _ hi _ v e).2.symm
    rw [if_neg d]
    have emp : B.filter (G i) = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro j hj
      obtain ⟨u,g⟩ := mem_filter.mp hj
      exact d (sep _ hi _ u g).1
    simp [emp]
  simpa [sum_add_distrib,ha,twiceEdges] using sum_le_sum h

private lemma pendant (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (size : 4 ≤ X.card) (dense : 4*X.card ≤ twiceEdges G X + 8)
    (pat : Cone.Pattern X G r M) (ha : a ∈ X)
    (leaf : ∀ j ∈ X, G a j → j = b) : Apex G X := by
  let S := X.erase a
  have card : S.card + 1 = X.card := card_erase_add_one ha
  have sub : S ⊆ X := erase_subset ..
  have cost : (S.filter (G a)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨u,g⟩ := mem_filter.mp hi
    obtain ⟨v,e⟩ := mem_filter.mp hj
    exact (leaf _ (sub u) g).trans (leaf _ (sub v) e).symm
  have eq := edge_insert sym loop (show a ∉ S from not_mem_erase a X)
  rw [show insert a S = X from insert_erase ha] at eq
  obtain ⟨Z,z,_,rest,small,_⟩ := deficit_budget (d:=0) (nested_cuts sym loop pat)
    sub (by omega) (by omega)
  obtain ⟨x,hx,meet⟩ : ∃ x ∈ S, ∀ i ∈ Z, i = x := by
    rcases Z.eq_empty_or_nonempty with emp|⟨x,hx⟩
    · obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
      exact ⟨x,hx,by simp [emp]⟩
    exact ⟨x,z hx,fun i hi => card_le_one.mp small _ hi _ hx⟩
  refine ⟨x,sub hx,?_⟩
  intro T st ne
  by_cases h : a ∈ T
  · have right (i) (hi : i ∈ T) (g : G a i) : i = b := leaf _ (mem_erase.mp (st hi)).2 g
    exact ⟨a,h,fun i hi j hj g e => (right _ hi g).trans (right _ hj e).symm⟩
  apply rest T _ ne
  intro i hi
  obtain ⟨ix,u⟩ := mem_erase.mp (st hi)
  exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun e => h (e ▸ hi),u⟩,fun t => ix (meet _ t)⟩

theorem bridge_apex (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (size : 4 ≤ X.card) (dense : 4*X.card ≤ twiceEdges G X + 8)
    (p : Bridge G X a b) (pat : Cone.Pattern X G r M) : Apex G X := by
  obtain ⟨_,A,sub,ha,hb,cut⟩ := p
  let B := X \ A
  have v : B ⊆ X := sdiff_subset
  have side (i) (hi : i ∈ X) : i ∈ A ∨ i ∈ B := by
    by_cases y : i ∈ A
    · exact .inl y
    exact .inr (mem_sdiff.mpr ⟨hi,y⟩)
  by_cases sa : A.card ≤ 1
  · apply pendant (a:=a) (b:=b) sym loop size dense pat (sub ha)
    intro i hi g
    rcases side _ hi with h|h
    · exact (loop _ ((card_le_one.mp sa _ h _ ha) ▸ g)).elim
    exact (cut a ha i h g).2
  by_cases sb : B.card ≤ 1
  · apply pendant (a:=b) (b:=a) sym loop size dense pat (v hb)
    intro i hi g
    rcases side _ hi with h|h
    · exact (cut i h b hb (sym _ _ g)).1
    exact (loop _ ((card_le_one.mp sb _ h _ hb) ▸ g)).elim
  have u := (Cone.saturation pat sym loop A sub (by omega)).1
  have w := (Cone.saturation pat sym loop B v (by omega)).1
  have l := half_cut (B:=B) ha cut
  have q := half_cut (A:=B) (B:=A) (b:=a) hb
    (fun i hi j hj g => (cut j hj i hi (sym _ _ g)).symm)
  rw [union_comm B A] at q
  have dis : Disjoint A B := disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 i
  have total : A ∪ B = X := Subset.antisymm (union_subset sub v) (fun i hi => mem_union.mpr (side i hi))
  have count := card_union_of_disjoint dis
  rw [total] at count
  have edges : twiceEdges G X ≤ twiceEdges G A + 1 + (twiceEdges G B + 1) := by
    rw [← total]
    unfold twiceEdges
    rw [sum_union dis]
    exact Nat.add_le_add l q
  omega

theorem bridge_boundary (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (size : 4 ≤ X.card) (dense : 4*X.card ≤ twiceEdges G X + 8)
    (p : Bridge G X a b) : Decides G X (Apex G X) := by
  have cy := dense_cycle sym loop (card_pos.mp (by omega : 0 < X.card)) (by omega)
  apply derives (fun h => apex_gap sym loop h cy)
  intro no
  apply start_linear (d := 2) loop
  intro k hk
  by_contra bad
  obtain ⟨_,_,pat⟩ := get_back hk bad
  exact no (bridge_apex sym loop size dense p pat.toPattern)

end Rainbow.Overlap
