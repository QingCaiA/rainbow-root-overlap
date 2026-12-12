import Rainbow.Gluing
import Rainbow.Slot

/-! A saturated set forces its unique false vertex to be a centre.
Every other vertex of that set is true, even when the centre is not unique. -/

namespace Rainbow.Overlap
open Finset Graph Defect Joint
variable {W : Type*} [DecidableEq W] {G : W → W → Prop}
  {A B X : Finset W} {c : W} {s : W → Bool} {r : W → ℕ}

variable [DecidableRel G]

private lemma leaves_count (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (h : Leaves G A) (ne : A.Nonempty) : twiceEdges G A + 2 ≤ 2*A.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain ⟨x,hx,one⟩ := h A Subset.rfl ne
    let T := A.erase x
    have sub : T ⊆ A := erase_subset ..
    have d : T.card + 1 = A.card := card_erase_add_one hx
    have e : twiceEdges G A = twiceEdges G T + 2*(T.filter (G x)).card := by
      rw [← edge_insert sym loop (show x ∉ T from not_mem_erase _ _),show insert x T = A from insert_erase hx]
    rcases T.eq_empty_or_nonempty with emp|non
    · rw [emp] at e
      have empty : twiceEdges G ∅ = 0 := by simp [twiceEdges]
      simp only [empty,filter_empty,card_empty,mul_zero,add_zero] at e
      simp [emp] at d
      omega
    have lim : (T.filter (G x)).card ≤ 1 :=
      card_le_one.mpr fun a ha b hb => one a (sub (mem_filter.mp ha).1) b
        (sub (mem_filter.mp hb).1) (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have old := ih T (erase_ssubset hx) (fun S u => h S (u.trans sub)) non
    omega

private lemma split_count (A : Finset W) (s : W → Bool) :
    twiceEdges G A =
    twiceEdges (fun x y => G x y ∧ (s x && s y) = false) A +
    twiceEdges G (A.filter (fun x => s x = true)) := by
  unfold twiceEdges
  rw [sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : s x = true
  · rw [if_pos h]
    let U := A.filter (fun y => G x y ∧ (s x && s y) = false)
    let V := (A.filter (fun y => s y = true)).filter (G x)
    have dis : Disjoint U V := by
      refine disjoint_left.mpr ?_
      intro y hu hv
      have hy := (mem_filter.mp (mem_filter.mp hv).1).2
      have := (mem_filter.mp hu).2.2
      simp [h,hy] at this
    have eq : A.filter (G x) = U ∪ V := by
      ext y
      cases hy : s y <;> simp [U,V,h,hy]
    rw [eq,card_union_of_disjoint dis]
  simp [h,Bool.eq_false_iff.mpr h]

/-- Equality in the two forest counts fixes the false vertex simultaneously on all
saturated sets of size at least three. This uses the common order criterion. -/
theorem slot_centre (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Slot X G s r) (u : A ⊆ X) (n : 3 ≤ A.card)
    (da : 4*A.card ≤ twiceEdges G A + 6) :
    ∃ a, Cone.Centre A G a ∧ s a = false ∧ ∀ v ∈ A, s v = false → v = a := by
  let H := fun x y => G x y ∧ (s x && s y) = false
  let T := A.filter (fun x => s x = true)
  have f : Leaves H A := by
    intro Y sub ne
    obtain ⟨x,hx,lo⟩ := exists_min_image Y r ne
    exact ⟨x,hx,fun y hy z hz a b => p x (u (sub hx)) y (u (sub hy)) z (u (sub hz))
      a.1 b.1 (lo _ hy) (lo _ hz) (a.2.trans b.2.symm)⟩
  have t : Leaves G T := by
    intro Y sub ne
    obtain ⟨x,hx,lo⟩ := exists_min_image Y r ne
    refine ⟨x,hx,?_⟩
    intro y hy z hz a b
    obtain ⟨ax,_⟩ := mem_filter.mp (sub hx)
    obtain ⟨ay,sy⟩ := mem_filter.mp (sub hy)
    obtain ⟨az,sz⟩ := mem_filter.mp (sub hz)
    exact p x (u ax) y (u ay) z (u az) a b (lo _ hy) (lo _ hz) (by rw [sy,sz])
  have hs : ∀ x y, H x y → H y x := fun x y e =>
    ⟨sym _ _ e.1,by rw [Bool.and_comm]; exact e.2⟩
  have l := leaves_count hs (fun x h => loop _ h.1) f (card_pos.mp (by omega))
  have eq : twiceEdges G A = twiceEdges H A + twiceEdges G T := split_count _ _
  have small : T.card < A.card := by
    have sub : T ⊆ A := filter_subset ..
    by_contra! large
    have h := leaves_count sym loop t (card_pos.mp (by omega))
    rw [eq_of_subset_of_card_le sub large] at h
    omega
  have big : A.card ≤ T.card + 1 := by
    rcases T.eq_empty_or_nonempty with emp|non
    · have empty : twiceEdges G T = 0 := by simp [emp,twiceEdges]
      omega
    have h := leaves_count sym loop t non
    omega
  have missing : ∃ a ∈ A, a ∉ T := by
    by_contra! bad
    exact not_le_of_gt small (card_le_card (show A ⊆ T from fun y hy => bad y hy))
  obtain ⟨a,ha,miss⟩ := missing
  have sa : s a = false := Bool.eq_false_iff.mpr fun g => miss (mem_filter.mpr ⟨ha,g⟩)
  have same : T = A.erase a := by
    refine eq_of_subset_of_card_le ?_ (by have := card_erase_add_one ha; omega)
    intro y hy
    exact mem_erase.mpr ⟨fun e => miss (e ▸ hy),(mem_filter.mp hy).1⟩
  refine ⟨a,?_,sa,?_⟩
  · by_contra na
    rw [same] at t
    exact noncentre_remains sym loop ha da na t
  intro y hy no
  by_contra d
  have ty : y ∈ T := by rw [same]; exact mem_erase.mpr ⟨d,hy⟩
  exact Bool.false_ne_true (no.symm.trans (mem_filter.mp ty).2)

/-- This test works even if the two saturated sets have further overlap. -/
theorem glue_slot (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Slot X G s r) (u : A ⊆ X) (v : B ⊆ X) (ca : c ∈ A) (cb : c ∈ B)
    (ha : 3 ≤ A.card) (hb : 3 ≤ B.card)
    (da : 4*A.card ≤ twiceEdges G A + 6) (db : 4*B.card ≤ twiceEdges G B + 6) :
    (Cone.Centre A G c ∧ Cone.Centre B G c) ∨
    ((∃ a, Cone.Centre A G a ∧ a ≠ c) ∧ (∃ b, Cone.Centre B G b ∧ b ≠ c)) := by
  obtain ⟨a,ga,sa,ua⟩ := slot_centre sym loop p u ha da
  obtain ⟨b,gb,sb,ub⟩ := slot_centre sym loop p v hb db
  by_cases h : s c = false
  · exact .inl ⟨(ua c ca h).symm ▸ ga,(ub c cb h).symm ▸ gb⟩
  exact .inr ⟨⟨a,ga,fun e => h (e ▸ sa)⟩,⟨b,gb,fun e => h (e ▸ sb)⟩⟩

end Rainbow.Overlap
