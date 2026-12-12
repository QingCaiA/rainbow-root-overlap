import Rainbow.GlueSlot
import Rainbow.Bridge

/-! Two four-vertex paths with a common endpoint, each with its own cone vertex.
The common endpoint is not universal in either cone. -/
namespace Rainbow.Overlap.Example
open Finset Graph Defect Joint
abbrev V := Fin 9

noncomputable def A : Finset V := {0,1,2,6,8}
noncomputable def B : Finset V := {3,4,5,7,8}
noncomputable def X : Finset V := A ∪ B

/-- Paths 0,1,2,8 and 3,4,5,8. The two centres are 6 and 7. -/
def arc (x y : V) : Prop :=
  ((x.val = 0 ∨ x.val = 1 ∨ x.val = 3 ∨ x.val = 4) ∧ y.val = x.val+1) ∨
  ((x.val = 2 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7) ∧ y.val = 8) ∨
  (x.val < 3 ∧ y.val = 6) ∨ (3 ≤ x.val ∧ x.val < 6 ∧ y.val = 7)

def G (x y : V) : Prop := arc x y ∨ arc y x
noncomputable instance graphDec : DecidableRel G := by
  intro x y
  unfold G arc
  infer_instance

theorem sym (i j : V) (h : G i j) : G j i := h.symm

theorem loop : ∀ i, ¬ G i i := by decide

theorem size : X.card = 9 ∧ twiceEdges G X = 28 := by decide

theorem parts :
    A ∩ B = {8} ∧ A.card = 5 ∧ B.card = 5 ∧
    twiceEdges G A = 14 ∧ twiceEdges G B = 14 ∧
    (∀ x ∈ A.erase 8, ∀ y ∈ B.erase 8, ¬ G x y) ∧
    (∀ v, Cone.Centre A G v ↔ v = 6) ∧
    (∀ v, Cone.Centre B G v ↔ v = 7) := by
  unfold Cone.Centre
  decide

theorem triangles : ¬ TriangleFree G X := by
  intro tf
  exact tf 0 (by decide) 1 (by decide) 6 (by decide) (by decide) (by decide) (by decide)

theorem blocked : ¬ Clears G X := by
  obtain ⟨h,na,nb,ea,eb,sep,a,b⟩ := parts
  exact glue_obstruction sym loop h sep (by omega) (by omega)
    (fun z => (by decide : (8 : V) ≠ 6) ((a 8).mp z))
    (fun z => (by decide : (8 : V) ≠ 7) ((b 8).mp z))

theorem no_apex : ¬ Apex G X := by
  rintro ⟨x,hx,thin⟩
  have all : ∀ a ∈ X, ∃ b ∈ X, G a b := by decide
  obtain ⟨y,hy,e⟩ := all x hx
  exact blocked ⟨x,hx,y,hy,e,fun T sub => thin T (sub.trans (erase_subset ..))⟩

noncomputable def side (i : V) : Bool := decide (i.val ≠ 6 ∧ i.val ≠ 7)

theorem slots : Slot X G side Fin.val := by
  intro x _ y _ z _ a b h k e
  have f : ∀ x y z : V, G x y → G x z → x.val ≤ y.val → x.val ≤ z.val →
      (side x && side y) = (side x && side z) → y = z := by decide
  exact f x y z a b h k e

/-- The two centres are a feedback pair. Allowing just one common neighbour
in place of disjoint open neighbourhoods would already include this example. -/
theorem one_common :
    (6 : V) ∈ X ∧ (7 : V) ∈ X ∧ ¬ G 6 7 ∧
    (∀ z ∈ X, G z 6 ∧ G z 7 ↔ z = 8) ∧ ThinRest G X 6 7 := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  intro T sub ne
  have inc : T ⊆ X := (sub.trans (erase_subset ..)).trans (erase_subset ..)
  have yes (y) (hy : y ∈ T) : side y = true := by
    have all : ∀ z ∈ (X.erase 6).erase 7, side z = true := by decide
    exact all y (sub hy)
  obtain ⟨x,hx,lo⟩ := exists_min_image T Fin.val ne
  exact ⟨x,hx,fun y hy z hz a b => slots _ (inc hx) _ (inc hy) _ (inc hz)
    a b (lo _ hy) (lo _ hz) (by rw [yes _ hy,yes _ hz])⟩

/-- Taking a minimum numbered vertex works in every induced subgraph. -/
theorem degree : DegeneracyTwo G X := by
  constructor
  · intro T sub ne
    obtain ⟨x,hx,lo⟩ := exists_min_image T Fin.val ne
    refine ⟨x,hx,?_⟩
    rw [show 2 = (univ : Finset Bool).card by decide]
    refine card_le_card_of_injOn (fun y => side x && side y) (fun _ _ => mem_univ _) ?_
    intro y hy z hz eq
    obtain ⟨ty,xy⟩ := mem_filter.mp hy
    obtain ⟨tz,xz⟩ := mem_filter.mp hz
    exact slots x (sub hx) y (sub ty) z (sub tz) xy xz (lo y ty) (lo z tz) eq
  exact ⟨X,Subset.rfl,⟨0,by decide⟩,by decide⟩

/-- The standard two-neighbours argument from Rainbow.Ordered, here using
the minimum numbered member of the cycle itself. -/
private lemma no_cycle {T : Finset V} (sub : T ⊆ X)
    (same : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x.val ≤ y.val → x.val ≤ z.val →
      (side x && side y) = (side x && side z)) : ¬ HasCycle G T := by
  rintro ⟨l,f,p⟩
  obtain ⟨x,hx,lo⟩ := exists_min_image _ Fin.val
    (show ((range l).image f).Nonempty from
      ⟨f 0,mem_image_of_mem _ (mem_range.mpr (by have := p.1; omega))⟩)
  obtain ⟨a,b,d,ea,eb⟩ := p.two hx
  obtain ⟨ha,_,ga⟩ := p.arc ea
  obtain ⟨_,hb,gb⟩ := p.arc eb
  exact d (slots _ (sub (p.sub hx)) _ (sub (p.sub ha)) _ (sub (p.sub hb))
    (sym _ _ ga) gb (lo _ ha) (lo _ hb)
    (same _ (p.sub hx) _ (p.sub ha) _ (p.sub hb) (lo _ ha) (lo _ hb)))

theorem ordered : OrderedSplit X G := by
  let L := X.filter (fun x => x.val < 6)
  have sub : L ⊆ X := filter_subset ..
  have yes (x) (hx : x ∈ L) : side x = true := by
    have d := (mem_filter.mp hx).2
    simp only [side,decide_eq_true_eq]
    omega
  have late (x) (hx : x ∈ X \ L) : 6 ≤ x.val :=
    le_of_not_gt fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  refine ⟨L,sub,no_cycle sub ?_,no_cycle sdiff_subset ?_,?_⟩
  · intro x _ y hy z hz _ _
    rw [yes _ hy,yes _ hz]
  · intro x hx y _ z _ a b
    by_cases h : x.val = 8
    · have ey : y.val = 8 := le_antisymm (Nat.le_of_lt_succ y.isLt) (h ▸ a)
      have ez : z.val = 8 := le_antisymm (Nat.le_of_lt_succ z.isLt) (h ▸ b)
      rw [Fin.ext (ey.trans ez.symm)]
    have e : side x = false := by
      have := late _ hx
      simp only [side,decide_eq_false_iff_not]
      omega
    simp [e]
  intro T st ne
  obtain ⟨x,hx,lo⟩ := exists_min_image T Fin.val ne
  have inc : T ∪ (X \ L) ⊆ X := union_subset (st.trans sub) sdiff_subset
  have low (y) (hy : y ∈ T ∪ (X \ L)) : x.val ≤ y.val := by
    rcases mem_union.mp hy with a|a
    · exact lo y a
    exact (mem_filter.mp (st hx)).2.le.trans (late y a)
  have two (y) (hy : y ∈ T ∪ (X \ L)) (z) (hz : z ∈ T ∪ (X \ L))
      (a : G x y) (b : G x z) (e : side y = side z) : y = z :=
    slots x (sub (st hx)) y (inc hy) z (inc hz) a b (low y hy) (low z hz) (by rw [e])
  refine ⟨x,hx,?_,?_⟩
  · intro y hy z hz a b
    exact two y (mem_union_left _ hy) z (mem_union_left _ hz) a b
      ((yes _ (st hy)).trans (yes _ (st hz)).symm)
  intro a ha b hb d hd g h i
  have pigeon : side a = side b ∨ side a = side d ∨ side b = side d := by
    cases side a <;> cases side b <;> cases side d <;> simp
  exact pigeon.imp (two a ha b hb g h) (Or.imp (two a ha d hd g i) (two b hb d hd h i))

theorem separation :
    (OrderedSplit X G ∧ ∃ s r, Slot X G s r) ∧ ¬ Clears G X :=
  ⟨⟨ordered,_,_,slots⟩,blocked⟩

end Rainbow.Overlap.Example
