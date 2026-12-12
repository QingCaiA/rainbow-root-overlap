import Rainbow.Classification
import Rainbow.ReturnCut

/-! One global ranking across all saturated sets. Its restrictions
control edges to vertices outside the tested sets as well. -/
namespace Rainbow.Overlap
open Finset Graph Defect
variable {W : Type*} [DecidableEq W] {G M : W → W → Prop} {r : W → ℕ}
  {X S A B : Finset W} {k : ℕ}

theorem back_iff [DecidableRel G] (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (size : 2 ≤ X.card) (dense : 4*X.card ≤ twiceEdges G X + 8) :
    (∃ r M, Back X G r M) ↔ Apex G X ∨ RootCut G X :=
  ⟨fun ⟨_,_,p⟩ => shape sym loop size dense p,build_back sym loop⟩

def Highest (G : W → W → Prop) (X S : Finset W) (r : W → ℕ) (a : W) : Prop :=
  Cone.Centre S G a ∧ ∀ i ∈ S, i ≠ a → r i < r a ∧
    ∀ j ∈ X, G i j → j ≠ a → r j < r a

variable [DecidableRel G]

def Maxima (G : W → W → Prop) [DecidableRel G] (X : Finset W) : Prop :=
  ∃ r, ∀ S ⊆ X, 3 ≤ S.card → 4*S.card ≤ twiceEdges G S + 6 → ∃ a, Highest G X S r a

/-- Every non-centre of the tested set sees the same strict maximum on its
closed neighbourhood in the entire graph. -/
theorem highest (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Back X G r M) (sub : S ⊆ X) (size : 3 ≤ S.card)
    (dense : 4*S.card ≤ twiceEdges G S + 6) : ∃ a, Highest G X S r a := by
  obtain ⟨a,c,unique⟩ := (Cone.suffix p.toPattern sym loop S sub size).2 dense
  obtain ⟨x,hx,lo⟩ := exists_min_image S r (card_pos.mp (by omega))
  let T := S.erase x
  have st : T ⊆ S := erase_subset ..
  have sz : T.card+1 = S.card := card_erase_add_one hx
  have bd := (Cone.saturation p.toPattern sym loop T (st.trans sub) (by omega)).1
  have e := edge_insert sym loop (show x ∉ T from not_mem_erase _ _)
  rw [show insert x T = S from insert_erase hx] at e
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (by omega : 1 < (T.filter (G x)).card)
  obtain ⟨tu,xu⟩ := mem_filter.mp hu
  obtain ⟨tv,xv⟩ := mem_filter.mp hv
  have cut := (p.split x (sub hx) u (sub (st tu)) v (sub (st tv))
    (lo _ (st tu)) (lo _ (st tv)) xu xv ne).2
  have ma : M x a := by
    rcases cut with l|l
    · exact (unique x lo u (st tu) l.1) ▸ l.1
    exact (unique x lo v (st tv) l.1) ▸ l.1
  refine ⟨a,c,?_⟩
  intro i hi d
  have lt := p.finalSeg x a i ma (fun g => d (unique x lo i hi g))
  refine ⟨lt,?_⟩
  intro j hj ij ja
  by_contra! big
  have mi := p.nested x i a (lo _ hi) ma
  have mj := of_not_not (fun no => not_lt_of_ge big (p.finalSeg i a j mi no))
  rcases (p.split i (sub hi) j hj a (sub c.1) (lt.le.trans big) lt.le ij
    (sym _ _ (c.2 _ hi d)) ja).2 with l|l
  · exact l.2 mi
  exact l.2 mj

theorem maxima_linear (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (no : ¬ Maxima G X) :
    LinearGrowth G X ∧ ∀ k : ℕ, 1 ≤ k → Graph.Universal X G k (2*k) := by
  have h : ∀ k : ℕ, 1 ≤ k → Graph.Universal X G k (2*k) := by
    intro k hk
    by_contra bad
    obtain ⟨r,M,p⟩ := get_back hk bad
    exact no ⟨r,fun _ s n d => highest sym loop p s n d⟩
  exact ⟨start_linear loop h,h⟩

omit [DecidableEq W] [DecidableRel G] in
/-- A common vertex different from both chosen centres identifies the centres. -/
lemma identify {i a b : W} (sym : ∀ x y, G x y → G y x)
    (u : A ⊆ X) (v : B ⊆ X) (ha : Highest G X A r a) (hb : Highest G X B r b)
    (ca : i ∈ A) (cb : i ∈ B) (da : i ≠ a) (db : i ≠ b) : a = b := by
  by_contra d
  have l := (ha.2 i ca da).2 b (v hb.1.1) (sym _ _ (hb.1.2 _ cb db)) (Ne.symm d)
  exact not_lt_of_ge l.le ((hb.2 i cb db).2 a (u ha.1.1) (sym _ _ (ha.1.2 _ ca da)) d)

end Rainbow.Overlap
