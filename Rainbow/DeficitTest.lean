import Rainbow.Deficit
import Rainbow.Forcing

/-! Linear thresholds from failures on any subgraph. -/
namespace Rainbow.Defect
open Finset Graph
variable {W : Type*} [DecidableEq W] {X S : Finset W} {G H : W → W → Prop}
    [DecidableRel G]

/-- The choice of realization is independent of all the cuts tested. -/
theorem simultaneous_cuts {k n : ℕ} (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (w : Fin k → ℕ) (sum : (∑ i,w i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧
      ∀ (A : Type*) [DecidableEq A] (T : Finset A) (J : A → A → Prop) [DecidableRel J],
        (∀ i j, J i j → J j i) → (∀ i, ¬ J i i) →
        Graph.Copy c T J → NestedCuts J T := by
  obtain ⟨c,m,h⟩ := Cone.simultaneous hk hn w sum
  refine ⟨c,m,?_⟩
  rintro A _ T J _ sym loop cp
  obtain ⟨_,_,p⟩ := h A T J cp
  exact nested_cuts sym loop p

/-- Only the smaller graph needs the failed test. -/
theorem failed_cuts (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (hl : ∀ i, ¬ H i i) (sub : S ⊆ X)
    (inc : ∀ i ∈ S, ∀ j ∈ S, G i j → H i j) (bad : ¬ NestedCuts G S) :
    Cone.Linear X H ∧ ∀ k : ℕ, 1 ≤ k → Graph.Universal X H k (2*k) := by
  have no : ¬ ∃ r M, Cone.Pattern X H r M := by
    rintro ⟨r,M,p⟩
    apply bad
    refine nested_cuts sym loop (r := r) (M := M) ⟨p.nested,?_⟩
    intro i hi j hj v hv lj lv ij iv ne
    exact p.split _ (sub hi) _ (sub hj) _ (sub hv) lj lv
      (inc i hi j hj ij) (inc i hi v hv iv) ne
  exact ⟨Cone.threshold hl no,fun _ hk => Cone.exclude no hk⟩

/-- If the defect is at most d and the subset has at least d+3 vertices,
a total budget of d+1 must accommodate both deletion and non-domination. -/
theorem deficit_linear (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (hl : ∀ i, ¬ H i i) (sub : S ⊆ X)
    (inc : ∀ i ∈ S, ∀ j ∈ S, G i j → H i j)
    {d : ℕ} (size : d+3 ≤ S.card) (density : 4*S.card ≤ twiceEdges G S + 6 + 2*d)
    (reject : ∀ Z ⊆ S, Leaves G Z → Leaves G (S \ Z) → Z.card ≤ d+1 →
      (charged G S Z).card ≤ d+1 → False) :
    Cone.Linear X H ∧ ∀ k : ℕ, 1 ≤ k → Graph.Universal X H k (2*k) := by
  refine failed_cuts sym loop hl sub inc ?_
  intro h
  obtain ⟨Z,s,l,t,m,_,c⟩ := deficit_budget h Subset.rfl (by omega) density
  exact reject Z s l t m (c (by omega))

theorem deficit_two (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (hl : ∀ i, ¬ H i i) (sub : S ⊆ X)
    (inc : ∀ i ∈ S, ∀ j ∈ S, G i j → H i j)
    (size : 5 ≤ S.card) (density : 4*S.card ≤ twiceEdges G S + 10)
    (reject : ∀ Z ⊆ S, Leaves G Z → Leaves G (S \ Z) → Z.card ≤ 3 →
      (charged G S Z).card ≤ 3 → False) :
    Cone.Linear X H ∧ ∀ k : ℕ, 1 ≤ k → Graph.Universal X H k (2*k) :=
  deficit_linear sym loop hl sub inc (d := 2) size (by omega) reject

end Rainbow.Defect
