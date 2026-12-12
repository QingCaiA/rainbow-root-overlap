import Rainbow.ForcePairs
import Rainbow.Clearing
import Rainbow.DeficitTest

/-! A threshold dichotomy without any restriction on the construction order
or any degeneracy assumption. -/
namespace Rainbow.Defect
open Filter Finset Graph
set_option linter.unusedSectionVars false
variable {W : Type*} [DecidableEq W] {G H : W → W → Prop} {S X : Finset W}

def Clears (G : W → W → Prop) (S : Finset W) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, G a b ∧ ThinRest G S a b

def LinearGrowth (G : W → W → Prop) (S : Finset W) : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | Graph.Universal S G k n} N ∧ k ≤ D*N ∧ N ≤ D*k

def Gap (G : W → W → Prop) (S : Finset W) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | Graph.Universal S G k n} N ∧
      powerScale k < (L:ℝ)*N ∧ (N:ℝ) ≤ 801*scale k

def Superlinear (G : W → W → Prop) (S : Finset W) : Prop :=
  ∀ D : ℕ, ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | Graph.Universal S G k n} N ∧ D*k < N

theorem pair_lower (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (p : TwoRoots G S) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∀ N : ℕ,
      Graph.Universal S G k N → powerScale k < (L:ℝ)*N := by
  obtain ⟨L,pos,h⟩ := force_all S.card
  refine ⟨L,pos,?_⟩
  filter_upwards [h] with k hk
  obtain ⟨n,lo,w,ws,_,hit⟩ := hk
  intro N hn
  have high : n < N := by
    by_contra! e
    obtain ⟨c,sc,m,nc⟩ := hn _ e w ws
    exact nc (hit c ⟨sc,m⟩ W G S sym loop p le_rfl)
  exact lo.trans_lt (mul_lt_mul_of_pos_left (by exact_mod_cast high) (by positivity))

private lemma cycle_bound (cy : HasCycle G S) :
    ∀ᶠ k : ℕ in atTop, Graph.Universal S G k ⌈800*scale k⌉₊ := by
  obtain ⟨l,a,p⟩ := cy
  obtain ⟨pf,cc⟩ := one_ring p.1 a p.2.1 p.2.2.1
  filter_upwards [cyclic_upper cc] with k hk
  intro n hn w hw
  obtain ⟨c,sc,m,no⟩ := hk n hn w hw
  refine ⟨c,sc,m,?_⟩
  rintro ⟨f,inj,rain⟩
  apply no
  refine ⟨f,fun _ hx _ hy e => inj (p.sub hx) (p.sub hy) e,?_⟩
  rintro ⟨i,j⟩ ij ⟨u,v⟩ uv eq
  obtain ⟨hi,hj,e⟩ := p.arc ij
  obtain ⟨hu,hv,g⟩ := p.arc uv
  rcases rain i (p.sub hi) j (p.sub hj) e u (p.sub hu) v (p.sub hv) g eq with h|⟨rfl,rfl⟩
  · exact Prod.ext h.1 h.2
  exact (oriented pf i j ij uv).elim

theorem pair_gap (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (p : TwoRoots G S) (cy : HasCycle G S) : Gap G S := by
  classical
  obtain ⟨L,pos,h⟩ := pair_lower sym loop p
  refine ⟨L,pos,?_⟩
  filter_upwards [h,cycle_bound cy,scale_large.eventually (eventually_ge_atTop 1)] with k hk u hs
  have hex : ∃ n, Graph.Universal S G k n := ⟨_,u⟩
  refine ⟨Nat.find hex,Nat.isLeast_find hex,hk _ (Nat.find_spec hex),?_⟩
  have hn : (Nat.find hex : ℝ) ≤ ↑⌈800 * scale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' hex u)
  have g := Nat.ceil_lt_add_one (by positivity : 0 ≤ 800 * scale k)
  linarith only [hn,g,hs]

theorem Gap.super (g : Gap G S) : Superlinear G S := by
  obtain ⟨L,pos,h⟩ := g
  intro D
  filter_upwards [h,eventually_gt_atTop ((L*D)^22),eventually_gt_atTop 0] with k hk big pk
  obtain ⟨N,m,lo,_⟩ := hk
  refine ⟨N,m,?_⟩
  have t : (↑(L*D:ℕ):ℝ)*k < powerScale k := by
    have a : (↑(L*D:ℕ):ℝ)^22 < k := by exact_mod_cast big
    by_contra! e
    have pos' : 0 ≤ powerScale k := Real.rpow_nonneg (by positivity) _
    have high := pow_le_pow_left₀ pos' e 22
    rw [powerScale_pow,mul_pow] at high
    have s := mul_lt_mul_of_pos_right a (show (0:ℝ) < (k:ℝ)^22 by positivity)
    exact not_lt_of_ge high (by simpa only [← pow_succ'] using s)
  rw [Nat.cast_mul,mul_assoc] at t
  exact_mod_cast (lt_of_mul_lt_mul_left (t.trans lo) (by positivity))

theorem Superlinear.excludes (g : Superlinear G S) : ¬ LinearGrowth G S := by
  rintro ⟨D,_,h⟩
  obtain ⟨k,⟨N,m,_,u⟩,M,l,b⟩ := (h.and (g D)).exists
  exact not_lt_of_ge ((m.unique l) ▸ u : M ≤ D*k) b

theorem linear_of_two (p : Cone.Linear S G) : LinearGrowth G S := by
  obtain ⟨D,_,h⟩ := p
  refine ⟨max D 2,by omega,?_⟩
  filter_upwards [h] with k hk
  obtain ⟨N,m,l,u⟩ := hk
  exact ⟨N,m,l.trans (Nat.mul_le_mul_right _ (le_max_left ..)),
    u.trans (Nat.mul_le_mul_right _ (le_max_right ..))⟩

variable [DecidableRel G]

/-- A dense triangle-free subgraph suffices. Edges of the target outside
this subgraph are unrestricted. -/
theorem obstruction (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (hl : ∀ i, ¬ H i i) (sub : S ⊆ X)
    (inc : ∀ i ∈ S, ∀ j ∈ S, G i j → H i j) (tf : TriangleFree G S)
    (size : 4 ≤ S.card) (dense : 4*S.card ≤ twiceEdges G S + 8)
    (no : ¬ Clears G S) :
    Cone.Linear X H ∧ ∀ k : ℕ, 1 ≤ k → Graph.Universal X H k (2*k) := by
  have bad : ¬ ∃ r M, Cone.Pattern X H r M := by
    rintro ⟨r,M,p⟩
    apply no
    apply clearing sym loop tf size dense (r := r) (M := M)
    refine ⟨p.nested,?_⟩
    intro i hi j hj v hv lj lv ij iv ne
    exact p.split _ (sub hi) _ (sub hj) _ (sub hv) lj lv
      (inc i hi j hj ij) (inc i hi v hv iv) ne
  exact ⟨Cone.threshold hl bad,fun _ hk => Cone.exclude bad hk⟩

theorem boundary (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (tf : TriangleFree G S) (size : 4 ≤ S.card) (dense : 4*S.card ≤ twiceEdges G S + 8) :
    (LinearGrowth G S ↔ ¬ Clears G S) ∧
    (Superlinear G S ↔ Clears G S) ∧ (Gap G S ↔ Clears G S) ∧
    (Clears G S ↔ TwoRoots G S) ∧
    (Clears G S ↔ ∃ r M, Cone.Pattern S G r M) := by
  have cy := dense_cycle sym loop (card_pos.mp (by omega : 0 < S.card)) (by omega)
  have a : Clears G S → TwoRoots G S := by
    rintro ⟨x,hx,y,hy,e,t⟩
    exact ⟨x,hx,y,hy,fun ne => loop _ (ne ▸ e),fun z hz u v => tf _ hz _ hx _ hy u v e,t⟩
  have b : TwoRoots G S → Gap G S := fun t => pair_gap sym loop t cy
  have j : ¬ Clears G S → LinearGrowth G S := fun no => linear_of_two
    (obstruction sym loop loop Subset.rfl (fun _ _ _ _ e => e) tf size dense no).1
  have f : Superlinear G S → Clears G S := fun g => of_not_not (fun h => g.excludes (j h))
  refine ⟨⟨fun l e => (b (a e)).super.excludes l,j⟩,⟨f,fun e => (b (a e)).super⟩,
    ⟨fun g => f g.super,fun e => b (a e)⟩,⟨a,fun t => f (b t).super⟩,⟨?_,?_⟩⟩
  · intro e
    exact of_not_not fun no => (b (a e)).super.excludes (linear_of_two (Cone.threshold loop no))
  rintro ⟨_,_,p⟩
  exact clearing sym loop tf size dense p

end Rainbow.Defect
