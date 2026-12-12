import Rainbow.Spines

/-! A new vertex may use either anchor, chosen at the moment of extension. -/
namespace Rainbow.Defect
open Finset
variable {V C : Type*} {c : V → V → C} {x z y : V} {d j : ℕ}

noncomputable def Reach (c : V → V → C) (d : ℕ) (x z : V) : ℕ → V → Prop :=
  Nat.rec (motive := fun _ => V → Prop) (fun y => x ≠ y ∧ z ≠ y)
    (fun _ prev y => (x ≠ y ∧ z ≠ y) ∧
      ∀ a, a = x ∨ a = z → ∀ F : Finset C, F.card ≤ d →
      ∃ u, prev u ∧ y ≠ u ∧ c a u ≠ c y u ∧ c a u ∉ F ∧ c y u ∉ F)

def Supply (c : V → V → C) (d : ℕ) (x z : V) : Prop :=
  ∀ a, a = x ∨ a = z → ∀ F : Finset C, F.card ≤ d →
    ∃ u, Reach c d x z (d+1) u ∧ c a u ∉ F

lemma down (h : Reach c d x z (j+1) y) : Reach c d x z j y := by
  induction j generalizing y with
  | zero => exact h.1
  | succ j ih =>
    refine ⟨h.1,fun a ha F hf => ?_⟩
    obtain ⟨u,b,g⟩ := h.2 a ha F hf
    exact ⟨u,ih b,g⟩

end Rainbow.Defect
