import Rainbow.Concentration
import Rainbow.DoubleView

/-! From prescribed colour mass to many vertices with two choices of palette. -/
namespace Rainbow.Defect
open Finset Book Canopy
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S T : Finset V} {c : V → V → C} {B : Finset C} {b A m h : ℕ}

/-- Lightness is checked at the source. -/
def Incoming (c : V → V → C) (S : Finset V) (m : ℕ) (B : Finset C) (y x : V) : Prop :=
  Light c S m x y ∧ c x y ∈ B

def Diverse (c : V → V → C) (S : Finset V) (m h : ℕ) (B : Finset C) (y : V) : Prop :=
  6*h ≤ count S (Incoming c S m B y) ∧
  ∀ i ∈ B, 2*h ≤ count S (fun x => Light c S m x y ∧ c x y ≠ i)

/-- Restrict the endpoints but keep lightness measured in the ambient set. -/
private lemma incoming_sum (H : Caps c S B b A) (sub : T ⊆ S) (pm : 1 ≤ m)
    (mh : S.card*(2*A) ≤ h*m*m) (D : Finset C) :
    mass c T D ≤ 2*(∑ y ∈ T, count T (Incoming c S m D y)) + T.card*h := by
  let R (y x : V) := Incoming c S m D y x
  let P := Mutual c S D m
  have step (x : V) (_hx : x ∈ T) : (nbr c T D x).card ≤
      count T (R x) + (count T (fun y => R y x) + h) := by
    have small : count T (P x) ≤ h := by
      apply le_trans (show count T (P x) ≤ count S (P x) from card_le_card
        fun _ e => mem_sel.mpr ⟨sub (mem_sel.mp e).1,(mem_sel.mp e).2⟩)
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pm pm)
      rw [← mul_assoc, ← mul_assoc]
      exact (heavy (Subset.refl S) (fun i (_ : i ∈ D) => H.all i) x).trans mh
    apply le_trans _ (Nat.add_le_add_left (Nat.add_le_add_left small _) _)
    apply le_trans _ (Nat.add_le_add_left (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro y hy
    obtain ⟨ty,ne,d⟩ := mem_nbr.mp hy
    by_cases a : (nbr c S {c x y} x).card ≤ m
    · exact mem_union_right _ (mem_union_left _ (mem_sel.mpr ⟨ty,⟨ne,a⟩,d⟩))
    by_cases l : (nbr c S {c x y} y).card ≤ m
    · apply mem_union_left
      exact mem_sel.mpr ⟨ty,⟨ne.symm,by rw [H.sym y x];exact l⟩,by rw [H.sym y x];exact d⟩
    exact mem_union_right _ (mem_union_right _ (mem_sel.mpr ⟨ty,d,by omega,by omega⟩))
  rw [mass_rows]
  apply (sum_le_sum step).trans
  rw [sum_add_distrib,sum_add_distrib,← swap_count T T R,sum_const,smul_eq_mul]
  rw [← add_assoc, two_mul]

private lemma focused (H : Caps c S B b A) (hy : ∀ y ∈ T, y ∈ S ∧
    ∃ i ∈ B, count S (fun x => Light c S m x y ∧ c x y ≠ i) < 2*h)
    (pm : 1 ≤ m) (mh : S.card*(2*A) ≤ h*m*m) (hb : h ≤ b) :
    T.card ≤ 8*b ∧ ∀ y ∈ T, count S (Incoming c S m B y) ≤ 3*b := by
  have sub : T ⊆ S := fun y ty => (hy y ty).1
  have cap (y) (ty : y ∈ T) (D : Finset C) :
      count S (Incoming c S m D y) ≤ 3*b := by
    obtain ⟨sy,i,bi,few⟩ := hy y ty
    have p := degree_bound H.sym sy (H.small _ bi)
    have incl : sel S (Incoming c S m D y) ⊆ nbr c S {i} y ∪
        sel S (fun x => Light c S m x y ∧ c x y ≠ i) := by
      intro x hx
      obtain ⟨sx,a,_⟩ := mem_sel.mp hx
      by_cases e : c x y = i
      · exact mem_union_left _ (mem_nbr.mpr ⟨sx,a.1.symm,mem_singleton.mpr ((H.sym y x).trans e)⟩)
      exact mem_union_right _ (mem_sel.mpr ⟨sx,a,e⟩)
    exact (card_le_card incl).trans ((card_union_le _ _).trans (by
      unfold count at few
      omega))
  refine ⟨?_,fun y ty => cap y ty B⟩
  rcases T.eq_empty_or_nonempty with rfl|ne
  · simp
  have t := incoming_sum H sub pm mh univ
  have s := times T (3*b) (f := fun y => count T (Incoming c S m univ y)) (by
    intro y ty
    exact le_trans (card_le_card (show sel T (Incoming c S m univ y) ⊆
        sel S (Incoming c S m univ y) from fun _ e =>
          mem_sel.mpr ⟨sub (mem_sel.mp e).1,(mem_sel.mp e).2⟩)) (cap y ty univ))
  have all : T.card*T.card ≤ mass c T univ + T.card := by
    rw [mass_rows]
    have f := below T T.card (f := fun x => (nbr c T univ x).card + 1) (by
      intro x hx
      have e : nbr c T univ x = T.erase x := by ext; simp [mem_nbr,ne_comm,and_comm]
      change T.card ≤ (nbr c T univ x).card + 1
      rw [e,card_erase_add_one hx])
    simpa only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] using f
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr ne)
  linarith only [t,s,all,Nat.mul_le_mul_left T.card hb,Nat.mul_le_mul_left T.card H.pos]

/-- Concentration in one small colour costs quadratically in the small cap. -/
theorem many_diverse (H : Caps c S B b A) (pm : 1 ≤ m)
    (mh : S.card*(2*A) ≤ h*m*m) (hb : h ≤ b)
    (large : 15*S.card*h + 48*b*b < mass c S B) :
    h ≤ count S (Diverse c S m h B) := by
  by_contra! few
  let U := sel S (Diverse c S m h B)
  let Q (y : V) := ∃ i ∈ B, count S (fun x => Light c S m x y ∧ c x y ≠ i) < 2*h
  let T := sel S Q
  let r (y : V) := count S (Incoming c S m B y)
  have small := focused (T := T) H (fun _ e => mem_sel.mp e) pm mh hb
  have u : U.card < h := few
  have tu : (∑ y ∈ U, r y) ≤ h*S.card :=
    (times U S.card (f := r) (fun y _ => card_le_card (filter_subset _ _))).trans
      (Nat.mul_le_mul_right _ u.le)
  have tt : (∑ y ∈ T, r y) ≤ 8*b*(3*b) :=
    (times T (3*b) small.2).trans (Nat.mul_le_mul_right _ small.1)
  have step (y) (_sy : y ∈ S) :
      r y ≤ 6*h + (if Diverse c S m h B y then r y else 0) +
        (if Q y then r y else 0) := by
    split_ifs with e f f
    · omega
    · omega
    · omega
    have bd : r y < 6*h := by
      by_contra! a
      exact e ⟨a,fun i bi => le_of_not_gt fun lt => f ⟨i,bi,lt⟩⟩
    omega
  have total := sum_le_sum step
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,sum_const,smul_eq_mul] at total
  have tot : (∑ y ∈ S, r y) ≤ S.card * (6*h) + (∑ y ∈ U, r y) + ∑ y ∈ T, r y := by
    convert total using 1
    congr 2
    ext
    simp only [T,mem_sel,mem_filter]
  have inc : mass c S B ≤ 2*(∑ y ∈ S, r y) + S.card*h := incoming_sum H Subset.rfl pm mh B
  linarith only [large,tot,tu,tt,inc]

end Rainbow.Defect
