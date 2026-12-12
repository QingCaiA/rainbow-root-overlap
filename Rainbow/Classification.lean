import Rainbow.Roots

/-! The exceptional cases and the growth boundary. -/
namespace Rainbow.Overlap
open Filter Finset Graph Defect
variable {W : Type*} [DecidableEq W] {G : W → W → Prop} {X : Finset W} {k : ℕ}

def OverlapCut (G : W → W → Prop) (X : Finset W) : Prop :=
  ∃ a ∈ X, ∃ b ∈ X, G a b ∧ ThinRest G X a b ∧
    (∃ i ∈ X, G i a ∧ G i b) ∧ ∃ U, Branches G ((X.erase a).erase b) a b U

def Positive (G : W → W → Prop) (X : Finset W) : Prop := Apex G X ∨ TwoRoots G X

def Decides (G : W → W → Prop) (X : Finset W) (test : Prop) : Prop :=
  (LinearGrowth G X ↔ ¬ test) ∧ (Superlinear G X ↔ test) ∧ (Gap G X ↔ test)

/-- It suffices to inspect clearing edges in triangles. -/
def NoSeparation (G : W → W → Prop) (X : Finset W) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, G a b → ThinRest G X a b →
    (∃ i ∈ X, G i a ∧ G i b) → Connected G ((X.erase a).erase b)

theorem no_overlap (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (h : NoSeparation G X) : ¬ OverlapCut G X := by
  rintro ⟨a,ha,b,hb,ab,thin,⟨i,hi,ia,ib⟩,U,p⟩
  have conn := h a ha b hb ab thin ⟨i,hi,ia,ib⟩
  obtain ⟨z,hz⟩ := p.outside
  have it : i ∈ (X.erase a).erase b := mem_erase.mpr
    ⟨fun e => loop _ (e ▸ ib),mem_erase.mpr ⟨fun e => loop _ (e ▸ ia),hi⟩⟩
  obtain ⟨x,hx,out,y,hy,g⟩ := conn.2 U
    ⟨p.sub,fun s => (mem_sdiff.mp hz).2 (s (mem_sdiff.mp hz).1)⟩ ⟨i,p.joint _ it ia ib⟩
  exact out (p.closed _ hy _ hx (sym _ _ g))

theorem apex_clears (sym : ∀ i j, G i j → G j i)
    (cy : HasCycle G X) (h : Apex G X) : Clears G X := by
  obtain ⟨a,ha,thin⟩ := h
  have edge : ∃ b ∈ X, G a b := by
    by_contra! isolated
    obtain ⟨l,f,hf⟩ := cy
    have sub : (range l).image f ⊆ X.erase a := by
      intro x hx
      obtain ⟨_,_,_,_,e⟩ := hf.two hx
      obtain ⟨_,hu,g⟩ := hf.arc e
      exact mem_erase.mpr ⟨fun eq => isolated _ (hf.sub hu) (eq ▸ g),hf.sub hx⟩
    obtain ⟨x,hx,one⟩ := thin _ sub
      ⟨f 0,mem_image_of_mem _ (mem_range.mpr (by have := hf.1; omega))⟩
    obtain ⟨u,v,d,e,g⟩ := hf.two hx
    obtain ⟨hu,_,ux⟩ := hf.arc e
    obtain ⟨_,hv,xv⟩ := hf.arc g
    exact d (one _ hu _ hv (sym _ _ ux) xv)
  obtain ⟨b,hb,g⟩ := edge
  exact ⟨a,ha,b,hb,g,fun T s => thin T (s.trans (erase_subset ..))⟩

theorem good_gap (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (cy : HasCycle G X) (g : Positive G X) : Gap G X :=
  g.elim (fun h => apex_gap sym loop h cy) (fun h => pair_gap sym loop h cy)

theorem derives {P : Prop} (pos : P → Gap G X) (neg : ¬ P → LinearGrowth G X) :
    Decides G X P := by
  have back : Superlinear G X → P := fun h => of_not_not fun no => h.excludes (neg no)
  exact ⟨⟨fun l e => (pos e).super.excludes l,neg⟩,
    ⟨back,fun e => (pos e).super⟩,⟨fun g => back g.super,pos⟩⟩

omit [DecidableEq W] in
theorem start_linear {d : ℕ} (loop : ∀ i, ¬ G i i)
    (h : ∀ k : ℕ, 1 ≤ k → Graph.Universal X G k (d*k)) : LinearGrowth G X := by
  classical
  obtain ⟨L,_,lo⟩ := linear_lower X G loop
  refine ⟨L+d+1,by omega,?_⟩
  filter_upwards [lo,eventually_ge_atTop 1] with k low hk
  have ex : ∃ n, Graph.Universal X G k n := ⟨_,h k hk⟩
  exact ⟨Nat.find ex,Nat.isLeast_find ex,
    (low _ (Nat.find_spec ex)).trans (Nat.mul_le_mul_right _ (by omega)),
    (Nat.find_min' ex (h k hk)).trans (Nat.mul_le_mul_right _ (by omega))⟩

theorem get_back (hk : 1 ≤ k) (bad : ¬ Graph.Universal X G k (2*k)) :
    ∃ r M, Back X G r M := by
  unfold Graph.Universal at bad
  push_neg at bad
  obtain ⟨n,hn,w,sw,must⟩ := bad
  obtain ⟨c,ok,all⟩ := reverse_realization hk hn w sw
  exact all W X G (must c ok.1 ok.2)

/-- A feedback vertex or the two endpoints of an edge in no triangle. -/
def SimpleTest (G : W → W → Prop) (X : Finset W) : Prop :=
  Apex G X ∨ ∃ a ∈ X, ∃ b ∈ X, G a b ∧ ThinRest G X a b ∧
    ∀ i ∈ X, G i a → G i b → False

theorem simple_good (loop : ∀ i, ¬ G i i) (h : SimpleTest G X) : Positive G X := by
  rcases h with h|⟨a,ha,b,hb,e,f,no⟩
  · exact .inl h
  exact .inr ⟨a,ha,b,hb,fun eq => loop _ (eq ▸ e),no,f⟩

variable [DecidableRel G]

theorem inverse (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (size : 4 ≤ X.card) (dense : 4*X.card ≤ twiceEdges G X + 8)
    (hk : 1 ≤ k) (bad : ¬ Graph.Universal X G k (2*k)) :
    Clears G X ∧ (SimpleTest G X ∨ OverlapCut G X) := by
  obtain ⟨r,M,p⟩ := get_back hk bad
  rcases shape sym loop (by omega) dense p with apex|⟨a,ha,b,hb,ab,thin,u⟩
  · have cy := dense_cycle sym loop (card_pos.mp (by omega : 0 < X.card)) (by omega)
    exact ⟨apex_clears sym cy apex,.inl (.inl apex)⟩
  refine ⟨⟨a,ha,b,hb,ab,thin⟩,?_⟩
  by_cases h : ∃ i ∈ X, G i a ∧ G i b
  · exact .inr ⟨a,ha,b,hb,ab,thin,h,u⟩
  exact .inl (.inr ⟨a,ha,b,hb,ab,thin,fun i hi l e => h ⟨i,hi,l,e⟩⟩)

theorem no_clear (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (size : 4 ≤ X.card) (dense : 4*X.card ≤ twiceEdges G X + 8) (no : ¬ Clears G X) :
    LinearGrowth G X ∧ ∀ k : ℕ, 1 ≤ k → Graph.Universal X G k (2*k) := by
  have h : ∀ k : ℕ, 1 ≤ k → Graph.Universal X G k (2*k) := fun _ hk =>
    of_not_not fun bad => no (inverse sym loop size dense hk bad).1
  exact ⟨start_linear loop h,h⟩

theorem boundary (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (size : 4 ≤ X.card) (dense : 4*X.card ≤ twiceEdges G X + 8)
    (lim : OverlapCut G X → SimpleTest G X) : Decides G X (SimpleTest G X) := by
  have cy := dense_cycle sym loop (card_pos.mp (by omega : 0 < X.card)) (by omega)
  apply derives (fun h => good_gap sym loop cy (simple_good loop h))
  intro no
  apply start_linear (d:=2) loop
  intro k hk
  exact of_not_not fun bad => no ((inverse sym loop size dense hk bad).2.elim id lim)

theorem clean_boundary (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (size : 4 ≤ X.card) (dense : 4*X.card ≤ twiceEdges G X + 8)
    (h : NoSeparation G X) : Decides G X (SimpleTest G X) :=
  boundary sym loop size dense (fun e => (no_overlap sym loop h e).elim)

end Rainbow.Overlap
