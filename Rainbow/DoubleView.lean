import Rainbow.ForkDepth
import Rainbow.Depth

/-! Simultaneous failure for two pairs of anchors forces short lists.
The failing choice of anchor can depend on the vertex. -/
namespace Rainbow.Defect
open Finset Book Canopy
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S Y : Finset V} {c : V → V → C} {B : Finset C} {x z v w : V}
  {b A m d : ℕ}

private structure Blocked (c : V → V → C) (Y : Finset V) (d : ℕ) (x z : V) where
  r : V → Fin (d+2)
  a : V → V
  L : V → Finset C
  pick : ∀ y, a y = x ∨ a y = z
  short : ∀ y, (L y).card ≤ d
  hit : ∀ y ∈ Y, ∀ u ∈ Y, y ≠ u → r y = r u →
    c (a y) u ∈ L y ∨ c y u ∈ L y ∨ c y u = c (a y) u

private theorem blocked (bad : ¬ Supply c d x z)
    (away : ∀ y ∈ Y, x ≠ y ∧ z ≠ y) : Nonempty (Blocked c Y d x z) := by
  unfold Supply at bad
  push_neg at bad
  obtain ⟨a,pa,F,short,no⟩ := bad
  have opt (y : V) : ∃ i : Fin (d+2),
      (y ∈ Y → Reach c d x z i.val y) ∧
      (i.val = d+1 ∨ ¬ Reach c d x z (i.val+1) y) := by
    have h : ∃ j : ℕ, j = d+1 ∨ ¬ Reach c d x z (j+1) y := ⟨d+1,.inl rfl⟩
    have cap := Nat.find_min' h (show d+1 = d+1 ∨ ¬ Reach c d x z (d+1+1) y from .inl rfl)
    refine ⟨⟨Nat.find h,by omega⟩,?_,Nat.find_spec h⟩
    intro hy
    change Reach c d x z (Nat.find h) y
    cases he : Nat.find h with
    | zero => exact away y hy
    | succ j => exact of_not_not (fun l => Nat.find_min h (show j < Nat.find h by omega) (.inr l))
  choose r hr using opt
  have lists (y : V) : ∃ p : V, (p = x ∨ p = z) ∧ ∃ L : Finset C, L.card ≤ d ∧
      ∀ _ : y ∈ Y, ∀ u ∈ Y, y ≠ u → r y = r u →
      c p u ∈ L ∨ c y u ∈ L ∨ c y u = c p u := by
    by_cases h : y ∈ Y
    · rcases (hr y).2 with e|fail
      · refine ⟨a,pa,F,short,fun _ u hu _ eq => .inl (no u ?_)⟩
        rw [← e,eq]
        exact (hr u).1 hu
      change ¬ ((x ≠ y ∧ z ≠ y) ∧ ∀ p, p = x ∨ p = z → ∀ L : Finset C, L.card ≤ d →
        ∃ u, Reach c d x z (r y).val u ∧ y ≠ u ∧ c p u ≠ c y u ∧ c p u ∉ L ∧ c y u ∉ L) at fail
      push_neg at fail
      obtain ⟨p,hp,L,lim,block⟩ := fail (away y h)
      refine ⟨p,hp,L,lim,?_⟩
      intro _ u hu yu eq
      by_contra! all
      exact all.2.1 (block u (eq.symm ▸ (hr u).1 hu) yu (Ne.symm all.2.2) all.1)
    exact ⟨a,pa,F,short,fun hy => (h hy).elim⟩
  choose p hp L hl using lists
  exact ⟨r,p,L,hp,fun y => (hl y).1,fun y => (hl y).2⟩

/-- Each pair sees light colours. The two palettes at each witness are disjoint.
No inequality is required between colours from the same pair. -/
def Views (c : V → V → C) (S Y : Finset V) (m : ℕ) (x z v w : V) : Prop :=
  (∀ a, a = x ∨ a = z → ∀ y ∈ Y, Light c S m a y) ∧
  (∀ a, a = v ∨ a = w → ∀ y ∈ Y, Light c S m a y) ∧
  ∀ a, a = x ∨ a = z → ∀ p, p = v ∨ p = w → ∀ y ∈ Y, c a y ≠ c p y

noncomputable def loss (d : ℕ) := (d+2)^2 * (10*d+2)

theorem double_view (H : Caps c S B b A) (sub : Y ⊆ S) (hs : A ≤ m*m)
    (pos : 1 ≤ m) (views : Views c S Y m x z v w) (big : loss d * m < Y.card) :
    Supply c d x z ∨ Supply c d v w := by
  by_contra! h
  obtain ⟨P⟩ := blocked h.1 (Y := Y) (fun y hy =>
    ⟨(views.1 _ (.inl rfl) _ hy).1,(views.1 _ (.inr rfl) _ hy).1⟩)
  obtain ⟨Q⟩ := blocked h.2 (Y := Y) (fun y hy =>
    ⟨(views.2.1 _ (.inl rfl) _ hy).1,(views.2.1 _ (.inr rfl) _ hy).1⟩)
  have lim := fibres (Y := Y) (fun y => (P.r y,Q.r y))
    (m := 3*(d+d)*m + 2*(d*m+d*m+1)) (by
      intro T st same
      let D (y : V) := P.L y ∪ Q.L y
      let g (y u : V) := y = u ∨ c (P.a y) u ∈ P.L y ∨ c (Q.a y) u ∈ Q.L y
      refine local_bound H (st.trans sub) hs D (fun y _ =>
        (card_union_le _ _).trans (Nat.add_le_add (P.short _) (Q.short _))) g ?_ ?_
      · intro y _
        have a := banned T (P.a y) (P.L y) (light_cap (st.trans sub)
          (fun u hu => views.1 _ (P.pick y) _ (st hu)))
        have b' := banned T (Q.a y) (Q.L y) (light_cap (st.trans sub)
          (fun u hu => views.2.1 _ (Q.pick y) _ (st hu)))
        apply le_trans (card_le_card (show sel T (g y) ⊆ insert y
          (sel T (fun u => c (P.a y) u ∈ P.L y) ∪ sel T (fun u => c (Q.a y) u ∈ Q.L y)) from ?_))
        · exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
            (Nat.add_le_add (a.trans (Nat.mul_le_mul_right _ (P.short _)))
              (b'.trans (Nat.mul_le_mul_right _ (Q.short _))))) _)
        intro u hu
        obtain ⟨tu,e|e|e⟩ := mem_sel.mp hu
        · exact mem_insert.mpr (.inl e.symm)
        · exact mem_insert_of_mem (mem_union_left _ (mem_sel.mpr ⟨tu,e⟩))
        exact mem_insert_of_mem (mem_union_right _ (mem_sel.mpr ⟨tu,e⟩))
      intro y hy u hu ng _
      have yu : y ≠ u := fun e => ng (.inl e)
      obtain ⟨r,s⟩ := Prod.mk.inj (same y hy u hu)
      refine ⟨yu,?_⟩
      rcases P.hit _ (st hy) _ (st hu) yu r with l|l|l
      · exact (ng (.inr (.inl l))).elim
      · exact mem_union_left _ l
      rcases Q.hit _ (st hy) _ (st hu) yu s with t|t|t
      · exact (ng (.inr (.inr t))).elim
      · exact mem_union_right _ t
      exact (views.2.2 _ (P.pick _) _ (Q.pick _) _ (st hu) (l.symm.trans t)).elim)
  rw [Fintype.card_prod,Fintype.card_fin] at lim
  apply not_lt_of_ge (lim.trans ?_) big
  unfold loss
  rw [sq,mul_assoc _ (10*d+2) m]
  apply Nat.mul_le_mul_left
  linarith only [pos]

end Rainbow.Defect
