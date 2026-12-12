import Rainbow.Boundary

/-! The cuts are final segments in the column payment order.
Changing only the crossing positions preserves every colour class. -/
namespace Rainbow.Overlap
open Finset Graph Book Nested Cone Cuts
variable {k b n : ℕ} {W : Type*} [DecidableEq W] {X : Finset W} {G : W → W → Prop}

structure Back (X : Finset W) (G : W → W → Prop) (r : W → ℕ)
    (M : W → W → Prop) : Prop extends Pattern X G r M where
  finalSeg : ∀ x u v, M x u → ¬ M x v → r v < r u

private noncomputable def flipRows (p s : Fin k → Fin k) (d : Fin k → ℕ)
    (x : Fin k) (y : Fin b) := stripe p s d x y.rev

private lemma reverse_cost (p s : Fin k → Fin k) (q : Fin b → Fin k) (d : Fin k → ℕ)
    (i : Fin k) :
    mass (paint p (fun y : Fin b => y) q (flipRows p s d)) univ {i} =
    mass (paint p (fun y : Fin b => y) q (stripe p s d)) univ {i} := by
  have h (f : Fin k → Fin b → Fin k) :
      mass (paint p (fun y : Fin b => y) q f) univ {i} =
      2*bill univ (price (fun x : Fin k => x)) p i +
      2*bill univ (price (fun y : Fin b => y)) q i +
      2*(∑ x, ∑ y, if f x y = i then 1 else 0) := by
    convert paint_mass p (fun y : Fin b => y) q f i using 1
    unfold mass pairs
    congr 1
    ext e
    simp
  rw [h,h]
  have eq (x : Fin k) : (∑ y : Fin b, if flipRows p s d x y = i then 1 else 0 : ℕ) =
      ∑ y : Fin b, if stripe p s d x y = i then 1 else 0 :=
    Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)
  simp_rw [eq]

private noncomputable def rank : Fin k ⊕ Fin b → ℕ :=
  Sum.elim Fin.val (fun j => k + j.val)

private def mark (d : Fin k → ℕ) (x y : Fin k ⊕ Fin b) : Prop :=
  Sum.elim (fun _ => False) (fun j => Sum.elim (fun i => j.rev.val < d i) (fun _ => True) x) y

private lemma increasing {d : Fin k → ℕ} (mono : Monotone d) (a z y : Fin k ⊕ Fin b)
    (le : rank a ≤ rank z) (h : mark d a y) : mark d z y := by
  cases y with
  | inl j => exact h
  | inr j =>
    cases z with
    | inr v => trivial
    | inl v =>
      cases a with
      | inl i => exact lt_of_lt_of_le (show j.rev.val < d i from h) (mono (show i ≤ v from le))
      | inr u => simp [rank] at le; omega

private lemma terminal {d : Fin k → ℕ} (x u v : Fin k ⊕ Fin b)
    (yes : mark d x u) (no : ¬ mark d x v) : rank v < rank u := by
  cases u with
  | inl j => exact yes.elim
  | inr j =>
    cases v with
    | inl i => simp [rank]; omega
    | inr l =>
      cases x with
      | inl i =>
        simp only [mark,Sum.elim_inl,Sum.elim_inr,Fin.val_rev,rank] at yes no ⊢
        omega
      | inr i => exact (no trivial).elim

omit [DecidableEq W] in
theorem pattern_of_copy {d : Fin k → ℕ} {p s : Fin k → Fin k} {q : Fin b → Fin k}
    (mono : Monotone d)
    (cp : Graph.Copy (paint p (fun y : Fin b => y) q (flipRows p s d)) X G) :
    ∃ r M, Back X G r M := by
  obtain ⟨f,_,rain⟩ := cp
  let c := paint p (fun y : Fin b => y) q (flipRows p s d)
  refine ⟨rank ∘ f,fun x y => mark d (f x) (f y),⟨⟨fun a z y => increasing mono _ _ _,?_⟩,fun a z y => terminal _ _ _⟩⟩
  intro x hx y hy z hz ly lz xy xz ne
  have diff : c (f x) (f y) ≠ c (f x) (f z) := by
    intro e
    rcases rain x hx y hy xy x hx z hz xz e with h|h
    · exact ne h.2
    exact ne (h.2.trans h.1)
  simp only [Function.comp_apply] at ly lz
  cases e : f x with
  | inr j =>
    have same (v : Fin k ⊕ Fin b) (le : rank (Sum.inr j : Fin k ⊕ Fin b) ≤ rank v) :
        c (.inr j) v = q j := by
      cases v with
      | inl i => simp [rank] at le; omega
      | inr u =>
        have h : j ≤ u := Nat.le_of_add_le_add_left le
        simp [c,paint,min_eq_left h]
    rw [e] at diff ly lz
    exact (diff ((same _ ly).trans (same _ lz).symm)).elim
  | inl i =>
    classical
    have read (v : Fin k ⊕ Fin b) (le : rank (Sum.inl i : Fin k ⊕ Fin b) ≤ rank v) :
        c (.inl i) v = if mark d (.inl i) v then s i else p i := by
      cases v with
      | inl j =>
        have h : i ≤ j := le
        simp [c,paint,min_eq_left h,mark]
      | inr u => simp [c,paint,mark,flipRows,stripe]
    rw [e] at diff ly lz
    rw [read _ ly,read _ lz] at diff
    refine ⟨fun _ h => h,?_⟩
    by_cases h : mark d (.inl i) (f y) <;> by_cases l : mark d (.inl i) (f z) <;>
      simp [h,l] at diff ⊢

/-- The realization precedes the quantification over target graphs. -/
theorem reverse_realization (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (w : Fin k → ℕ) (sum : (∑ i,w i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧
      ∀ (A : Type*) [DecidableEq A] (S : Finset A) (H : A → A → Prop),
        Graph.Copy c S H → ∃ r M, Back S H r M := by
  let b := n-k
  have eb : k+b = n := by unfold b; omega
  obtain ⟨p,s,q,d,mono,eq⟩ := allocate (b := b) hk (by omega) w (by rw [eb]; exact sum)
  let e : Fin n ≃ Fin k ⊕ Fin b := Fintype.equivOfCardEq (by simp [eb])
  let c := paint p (fun y : Fin b => y) q (flipRows p s d)
  refine ⟨fun x y => c (e x) (e y),⟨fun x y => paint_sym _ _ _ _ _ _,
    fun i => (Unequal.transport e c i).trans ((reverse_cost p s q d i).trans (eq i))⟩,?_⟩
  rintro Z _ Y H ⟨g,inj,rain⟩
  exact pattern_of_copy (p := p) (s := s) (q := q) mono
    ⟨e ∘ g,fun _ hx _ hy h => inj hx hy (e.injective h),rain⟩

end Rainbow.Overlap
