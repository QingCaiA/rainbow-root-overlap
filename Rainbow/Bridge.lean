import Rainbow.Boundary

/-! A feedback vertex, and a pair of endpoints of a bridge.
The cycle bound and the least-start calculation below are retained
from Rainbow.Defect in Boundary. -/
namespace Rainbow.Overlap
open Filter Finset Graph Defect

variable {W : Type*} [DecidableEq W] {G : W → W → Prop} {X : Finset W} {a b : W}

/-- A single vertex meeting every cycle. -/
def Apex (G : W → W → Prop) (X : Finset W) : Prop :=
  ∃ a ∈ X, Leaves G (X.erase a)

/-- The edge is the only edge crossing a cut of the given vertex set. -/
def Bridge (G : W → W → Prop) (X : Finset W) (a b : W) : Prop :=
  G a b ∧ ∃ A ⊆ X, a ∈ A ∧ b ∈ X \ A ∧
    ∀ x ∈ A, ∀ y ∈ X \ A, G x y → x = a ∧ y = b

theorem bridge_pair (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (p : Bridge G X a b)
    (thin : ThinRest G X a b) : TwoRoots G X := by
  obtain ⟨_,A,sub,ha,hb,cross⟩ := p
  have h := mem_sdiff.mp hb
  refine ⟨a,sub ha,b,h.1,fun e => h.2 (e ▸ ha),?_,thin⟩
  intro z hz za zb
  by_cases q : z ∈ A
  · have e := (cross z q b hb zb).1
    exact loop _ (e ▸ za)
  have e := (cross a ha z (mem_sdiff.mpr ⟨hz,q⟩) (sym _ _ za)).2
  exact loop _ (e ▸ zb)

private noncomputable def padded (G : W → W → Prop) (i j : Option W) : Prop :=
  i.elim False (fun u => j.elim False (G u))

private lemma padding (p : Apex G X) :
    TwoRoots (padded G) (insert none (X.image some)) := by
  obtain ⟨a,ha,forest⟩ := p
  refine ⟨some a,mem_insert_of_mem (mem_image_of_mem _ ha),
    none,mem_insert_self ..,by simp,?_,?_⟩
  · rintro (_|z) _ _ h <;> exact h
  intro T sub ne
  let U := X.filter (fun x => some x ∈ T)
  have lift (y : Option W) (hy : y ∈ T) : ∃ i ∈ U, y = some i := by
    obtain ⟨d,h⟩ := mem_erase.mp (sub hy)
    obtain ⟨i,hi,e⟩ := mem_image.mp ((mem_insert.mp (mem_erase.mp h).2).resolve_left d)
    exact ⟨i,mem_filter.mpr ⟨hi,e.symm ▸ hy⟩,e.symm⟩
  have inc : U ⊆ X.erase a := by
    intro i hi
    obtain ⟨xi,ti⟩ := mem_filter.mp hi
    have q := (mem_erase.mp (mem_erase.mp (sub ti)).2).1
    exact mem_erase.mpr ⟨fun e => q (congrArg some e),xi⟩
  obtain ⟨y,hy⟩ := ne
  obtain ⟨i,hi,_⟩ := lift y hy
  obtain ⟨j,hj,one⟩ := forest U inc ⟨i,hi⟩
  refine ⟨some j,(mem_filter.mp hj).2,?_⟩
  intro u hu v hv
  obtain ⟨s,hs,rfl⟩ := lift u hu
  obtain ⟨t,ht,rfl⟩ := lift v hv
  exact fun e f => congrArg some (one s hs t ht e f)

/-- A budget forcing the padded graph also forces the original graph. -/
private lemma extend_start {k N : ℕ} (h : Graph.Universal X G k N) :
    Graph.Universal (insert none (X.image some)) (padded G) k N := by
  intro n hn w hw
  obtain ⟨c,s,m,free⟩ := h n hn w hw
  refine ⟨c,s,m,?_⟩
  rintro ⟨f,inj,rain⟩
  have lift (i) (hi : i ∈ X) : some i ∈ insert none (X.image some) :=
    mem_insert_of_mem (mem_image_of_mem _ hi)
  apply free
  refine ⟨f ∘ some,fun _ hi _ hj eq => Option.some.inj (inj (lift _ hi) (lift _ hj) eq),?_⟩
  intro i hi j hj e s hs t ht g eq
  simpa only [Option.some.injEq] using
    rain _ (lift i hi) _ (lift j hj) e _ (lift s hs) _ (lift t ht) g eq

private lemma cycle_bound (cy : HasCycle G X) :
    ∀ᶠ k : ℕ in atTop, Graph.Universal X G k ⌈800*scale k⌉₊ := by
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

theorem apex_gap (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (p : Apex G X) (cy : HasCycle G X) : Gap G X := by
  classical
  have s : ∀ i j, padded G i j → padded G j i := by
    rintro (_|i) (_|j) h <;> first | exact False.elim h | exact sym i j h
  have l : ∀ i, ¬ padded G i i := by
    rintro (_|i) h
    · exact h
    exact loop _ h
  obtain ⟨L,pos,h⟩ := pair_lower s l (padding p)
  refine ⟨L,pos,?_⟩
  filter_upwards [h,cycle_bound cy,scale_large.eventually (eventually_ge_atTop 1)] with k hk u hs
  have hex : ∃ n, Graph.Universal X G k n := ⟨_,u⟩
  refine ⟨Nat.find hex,Nat.isLeast_find hex,hk _ (extend_start (Nat.find_spec hex)),?_⟩
  have hn : (Nat.find hex : ℝ) ≤ ↑⌈800 * scale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' hex u)
  have g := Nat.ceil_lt_add_one (by positivity : 0 ≤ 800 * scale k)
  linarith only [hn,g,hs]

end Rainbow.Overlap
