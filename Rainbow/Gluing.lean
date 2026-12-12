import Rainbow.Boundary

/-! The behaviour of an edge deletion at a one-vertex union. -/
namespace Rainbow.Overlap
open Finset Graph Defect
variable {W : Type*} [DecidableEq W] {G : W → W → Prop} {A B X : Finset W} {c : W}

/-- Neither endpoint pair of an edge can hit two disjoint anticomplete cyclic sets. -/
theorem separated_no_clear (sym : ∀ x y, G x y → G y x)
    (u : A ⊆ X) (v : B ⊆ X) (dis : Disjoint A B)
    (sep : ∀ x ∈ A, ∀ y ∈ B, ¬ G x y)
    (fa : ¬ Leaves G A) (fb : ¬ Leaves G B) : ¬ Clears G X := by
  rintro ⟨a,_,b,_,ab,rest⟩
  have hits (T : Finset W) (sub : T ⊆ X) (h : ¬ Leaves G T) : a ∈ T ∨ b ∈ T := by
    by_contra! miss
    apply h
    intro U ut ne
    apply rest U _ ne
    intro x hx
    exact mem_erase.mpr ⟨fun eq => miss.2 (eq ▸ ut hx),
      mem_erase.mpr ⟨fun eq => miss.1 (eq ▸ ut hx),sub (ut hx)⟩⟩
  rcases hits A u fa with ha|ha <;> rcases hits B v fb with hb|hb
  · exact disjoint_left.mp dis ha hb
  · exact sep a ha b hb ab
  · exact sep b ha a hb (sym _ _ ab)
  exact disjoint_left.mp dis ha hb

/-- The positive side of the gluing test does not need universality of the joint. -/
theorem glue_leaves
    (sep : ∀ x ∈ A.erase c, ∀ y ∈ B.erase c, ¬ G x y)
    (fa : Leaves G (A.erase c)) (fb : Leaves G (B.erase c)) :
    Leaves G ((A ∪ B).erase c) := by
  intro T sub ne
  have cases' (x) (hx : x ∈ T) : x ∈ A.erase c ∨ x ∈ B.erase c := by
    obtain ⟨d,h⟩ := mem_erase.mp (sub hx)
    exact (mem_union.mp h).imp (fun a => mem_erase.mpr ⟨d,a⟩) (fun b => mem_erase.mpr ⟨d,b⟩)
  by_cases meet : (T ∩ A.erase c).Nonempty
  · obtain ⟨x,hx,one⟩ := fa _ inter_subset_right meet
    obtain ⟨tx,ax⟩ := mem_inter.mp hx
    have inside (y) (hy : y ∈ T) (g : G x y) : y ∈ T ∩ A.erase c :=
      mem_inter.mpr ⟨hy,(cases' _ hy).resolve_right fun by' => sep x ax y by' g⟩
    exact ⟨x,tx,fun y hy z hz e f => one y (inside _ hy e) z (inside _ hz f) e f⟩
  exact fb T (fun x hx => (cases' _ hx).resolve_left fun ax =>
    meet ⟨x,mem_inter.mpr ⟨hx,ax⟩⟩) ne

variable [DecidableRel G]

/-- Deleting a non-centre in a saturated part leaves at least as many edges as vertices. -/
theorem noncentre_remains (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (ha : c ∈ A) (dense : 4*A.card ≤ twiceEdges G A + 6)
    (miss : ¬ Cone.Centre A G c) : ¬ Leaves G (A.erase c) := by
  have lt : ((A.erase c).filter (G c)).card < (A.erase c).card := by
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset ..,fun eq => miss ⟨ha,?_⟩⟩
    intro x hx d
    exact (mem_filter.mp (eq.symm ▸ (mem_erase.mpr ⟨d,hx⟩ : x ∈ A.erase c) :
      x ∈ (A.erase c).filter (G c))).2
  have eq := edge_insert sym loop (not_mem_erase c A)
  rw [insert_erase ha] at eq
  have size := card_erase_add_one ha
  obtain ⟨l,f,p⟩ := dense_cycle sym loop (card_pos.mp (by omega : 0 < (A.erase c).card)) (by omega)
  intro thin
  obtain ⟨x,hx,one⟩ := thin _ p.sub
    ⟨f 0,mem_image_of_mem _ (mem_range.mpr (by have := p.1; omega))⟩
  obtain ⟨a,b,d,ea,eb⟩ := p.two hx
  obtain ⟨ha',_,ga⟩ := p.arc ea
  obtain ⟨_,hb',gb⟩ := p.arc eb
  exact d (one a ha' b hb' (sym _ _ ga) gb)

private lemma apart (inter : A ∩ B = {c}) :
    Disjoint (A.erase c) (B.erase c) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  have h := mem_inter.mpr ⟨(mem_erase.mp hx).2,(mem_erase.mp hy).2⟩
  rw [inter] at h
  exact (mem_erase.mp hx).1 (mem_singleton.mp h)

theorem glue_obstruction (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (inter : A ∩ B = {c}) (sep : ∀ x ∈ A.erase c, ∀ y ∈ B.erase c, ¬ G x y)
    (da : 4*A.card ≤ twiceEdges G A + 6) (db : 4*B.card ≤ twiceEdges G B + 6)
    (na : ¬ Cone.Centre A G c) (nb : ¬ Cone.Centre B G c) : ¬ Clears G (A ∪ B) := by
  obtain ⟨ha,hb⟩ := mem_inter.mp (by rw [inter]; simp : c ∈ A ∩ B)
  exact separated_no_clear sym ((erase_subset c A).trans subset_union_left)
    ((erase_subset c B).trans subset_union_right) (apart inter) sep
    (noncentre_remains sym loop ha da na) (noncentre_remains sym loop hb db nb)

private lemma count_disjoint (sym : ∀ x y, G x y → G y x) (dis : Disjoint A B)
    (sep : ∀ x ∈ A, ∀ y ∈ B, ¬ G x y) :
    twiceEdges G (A ∪ B) = twiceEdges G A + twiceEdges G B := by
  unfold twiceEdges
  rw [sum_union dis]
  congr 1
  · apply sum_congr rfl
    intro x hx
    congr 1
    ext y
    simp only [mem_filter,mem_union]
    exact ⟨fun h => ⟨h.1.resolve_right fun hy => sep x hx y hy h.2,h.2⟩,
      fun h => ⟨.inl h.1,h.2⟩⟩
  apply sum_congr rfl
  intro y hy
  congr 1
  ext x
  simp only [mem_filter,mem_union]
  exact ⟨fun h => ⟨h.1.resolve_left fun hx => sep x hx y hy (sym _ _ h.2),h.2⟩,
    fun h => ⟨.inr h.1,h.2⟩⟩

theorem glue_count (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (inter : A ∩ B = {c}) (sep : ∀ x ∈ A.erase c, ∀ y ∈ B.erase c, ¬ G x y) :
    twiceEdges G (A ∪ B) = twiceEdges G A + twiceEdges G B ∧
      (A ∪ B).card + 1 = A.card + B.card := by
  obtain ⟨ha,hb⟩ := mem_inter.mp (by rw [inter]; simp : c ∈ A ∩ B)
  have dis := apart inter
  have eq : insert c (A.erase c ∪ B.erase c) = A ∪ B := by
    ext x
    by_cases d : x = c
    · simp [d,ha]
    simp [d]
  have put := edge_insert sym loop (show c ∉ A.erase c ∪ B.erase c by simp)
  have pa := edge_insert sym loop (not_mem_erase c A)
  have pb := edge_insert sym loop (not_mem_erase c B)
  rw [insert_erase ha] at pa
  rw [insert_erase hb] at pb
  have fd : Disjoint ((A.erase c).filter (G c)) ((B.erase c).filter (G c)) :=
    dis.mono (filter_subset ..) (filter_subset ..)
  rw [eq,count_disjoint sym dis sep,filter_union,card_union_of_disjoint fd] at put
  refine ⟨by omega,?_⟩
  simpa only [inter,card_singleton] using card_union_add_card_inter A B

theorem glue_dense (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (inter : A ∩ B = {c}) (sep : ∀ x ∈ A.erase c, ∀ y ∈ B.erase c, ¬ G x y)
    (da : 4*A.card ≤ twiceEdges G A + 6) (db : 4*B.card ≤ twiceEdges G B + 6) :
    4*(A ∪ B).card ≤ twiceEdges G (A ∪ B) + 8 := by
  obtain ⟨e,n⟩ := glue_count sym loop inter sep
  omega

end Rainbow.Overlap
