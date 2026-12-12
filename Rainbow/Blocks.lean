import Rainbow.Maxima
import Rainbow.Example
import Rainbow.Sync
import Rainbow.BridgeCase

namespace Rainbow.Overlap
open Finset Graph Defect Joint Cone
variable {W : Type*} [DecidableEq W] {G : W → W → Prop} {s : W → Bool} {r : W → ℕ}
    {X A B : Finset W} {c : W} {k : ℕ}

/-- The two restrictions apply to the same abstract target. -/
theorem together (hk : 1 ≤ k) (bad : ¬ Graph.Universal X G k (8*k)) :
    (∃ l M, Back X G l M) ∧ ∃ s r, Slot X G s r := by
  refine ⟨get_back hk (fun h => bad (fun n hn => h n (by omega))),?_⟩
  unfold Graph.Universal at bad
  push_neg at bad
  obtain ⟨n,hn,w,ws,must⟩ := bad
  obtain ⟨d,ex,t,l,p,q,rule⟩ := synchronize hk hn w ws
  exact pull_slot rule (must d ex.1 ex.2)

omit [DecidableEq W] in
private lemma triple (p : Slot X G s r) (i) (hi : i ∈ X) (j) (hj : j ∈ X)
    (u) (hu : u ∈ X) (v) (hv : v ∈ X)
    (a : G i j) (b : G i u) (e : G i v)
    (l : r i ≤ r j) (m : r i ≤ r u) (n : r i ≤ r v)
    (d : j ≠ u) (f : j ≠ v) : u = v := by
  have g : (s i && s j) ≠ (s i && s u) := fun eq => d (p i hi j hj u hu a b l m eq)
  have h : (s i && s j) ≠ (s i && s v) := fun eq => f (p i hi j hj v hv a e l n eq)
  apply p i hi u hu v hv b e m n
  generalize (s i && s j) = y at g h
  generalize (s i && s u) = z at g ⊢
  generalize (s i && s v) = w at h ⊢
  cases y <;> cases z <;> cases w <;> simp_all only [ne_eq,not_true_eq_false]

theorem centre_leaves (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (p : Slot X G s r) (sub : A ⊆ X) (h : Centre A G c) : Leaves G (A.erase c) := by
  intro U su ne
  have mem (x) (hx : x ∈ U) := (mem_erase.mp (su hx)).2
  have d (x) (hx : x ∈ U) := (mem_erase.mp (su hx)).1
  have at' (x) (hx : x ∈ U) := h.2 x (mem x hx) (d x hx)
  obtain ⟨x,hx,lo⟩ := exists_min_image U r ne
  refine ⟨x,hx,?_⟩
  intro i hi j hj xi xj
  rcases le_total (r x) (r c) with a|a
  · exact triple p _ (sub (mem x hx)) _ (sub h.1) _ (sub (mem i hi)) _ (sub (mem j hj))
      (sym _ _ (at' x hx)) xi xj a (lo _ hi) (lo _ hj) (d _ hi).symm (d _ hj).symm
  exact triple p _ (sub h.1) x (sub (mem x hx)) i (sub (mem i hi)) j (sub (mem j hj))
    (at' x hx) (at' i hi) (at' j hj) a (a.trans (lo _ hi)) (a.trans (lo _ hj))
    (fun e => loop _ (e ▸ xi)) (fun e => loop _ (e ▸ xj))

/-- The only mixed case surviving the two local centre tests. -/
def Mixed (G : W → W → Prop) (A B : Finset W) (c : W) : Prop :=
  (Centre A G c ∨ Centre B G c) ∧ ¬ (Centre A G c ∧ Centre B G c) ∧
    (∃ a, Centre A G a ∧ a ≠ c) ∧ (∃ b, Centre B G b ∧ b ≠ c)

variable [DecidableRel G]

/-- Edges between the two pieces, and arbitrary further vertices, are allowed. -/
theorem block_inverse (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (u : A ⊆ X) (v : B ⊆ X) (inter : A ∩ B = {c})
    (ha : 3 ≤ A.card) (hb : 3 ≤ B.card)
    (da : 4*A.card ≤ twiceEdges G A + 6) (db : 4*B.card ≤ twiceEdges G B + 6)
    (hk : 1 ≤ k) (bad : ¬ Graph.Universal X G k (8*k)) :
    (Centre A G c ∧ Centre B G c ∧ Leaves G (A.erase c) ∧ Leaves G (B.erase c)) ∨
    Mixed G A B c := by
  obtain ⟨⟨l,M,h⟩,_,_,p⟩ := together hk bad
  obtain ⟨ca,cb⟩ := mem_inter.mp (by rw [inter];simp : c ∈ A ∩ B)
  by_cases both : Centre A G c ∧ Centre B G c
  · exact .inl ⟨both.1,both.2,centre_leaves sym loop p u both.1,centre_leaves sym loop p v both.2⟩
  refine .inr ⟨?_,both,(glue_slot sym loop p u v ca cb ha hb da db).resolve_left both⟩
  obtain ⟨a,h1⟩ := highest sym loop h u ha da
  obtain ⟨b,h2⟩ := highest sym loop h v hb db
  by_contra! no
  have x : c ≠ a := fun e => no.1 (e.symm ▸ h1.1)
  have y : c ≠ b := fun e => no.2 (e.symm ▸ h2.1)
  have eq := identify sym u v h1 h2 ca cb x y
  have mem : a ∈ A ∩ B := mem_inter.mpr ⟨h1.1.1,eq.symm ▸ h2.1.1⟩
  rw [inter] at mem
  exact x (mem_singleton.mp mem).symm

/-- No assumptions on the internal construction of the parts, or on
the degeneracy of their union. -/
theorem glued_boundary (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (inter : A ∩ B = {c}) (sep : ∀ x ∈ A.erase c, ∀ y ∈ B.erase c, ¬ G x y)
    (ha : 3 ≤ A.card) (hb : 3 ≤ B.card)
    (da : 4*A.card ≤ twiceEdges G A + 6) (db : 4*B.card ≤ twiceEdges G B + 6)
    (exception : ¬ Mixed G A B c) :
    Decides G (A ∪ B) (Leaves G ((A ∪ B).erase c)) := by
  have dense := glue_dense sym loop inter sep da db
  have n := (glue_count sym loop inter sep).2
  have cy := dense_cycle sym loop (card_pos.mp (by omega : 0 < (A ∪ B).card)) (by omega)
  apply derives
  · intro h
    have hc := (mem_inter.mp (by rw [inter];simp : c ∈ A ∩ B)).1
    exact apex_gap sym loop ⟨c,mem_union_left _ hc,h⟩ cy
  intro no
  apply start_linear (d:=8) loop
  intro k hk
  by_contra bad
  obtain ⟨_,_,l,f⟩ := (block_inverse sym loop subset_union_left subset_union_right inter
    ha hb da db hk bad).resolve_right exception
  exact no (glue_leaves sep l f)

/-- In particular, for two cones over forests, when neither joint
can also be a second centre, testing universality alone suffices. -/
theorem rigid_boundary (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (inter : A ∩ B = {c}) (sep : ∀ x ∈ A.erase c, ∀ y ∈ B.erase c, ¬ G x y)
    (ha : 3 ≤ A.card) (hb : 3 ≤ B.card)
    (da : 4*A.card ≤ twiceEdges G A + 6) (db : 4*B.card ≤ twiceEdges G B + 6)
    (ra : ∀ i, Centre A G i → Centre A G c → i = c)
    (rb : ∀ i, Centre B G i → Centre B G c → i = c)
    (fa : Centre A G c → Leaves G (A.erase c))
    (fb : Centre B G c → Leaves G (B.erase c)) :
    Decides G (A ∪ B) (Centre A G c ∧ Centre B G c) := by
  have ex : ¬ Mixed G A B c := by
    rintro ⟨h,_,⟨i,a,d⟩,⟨j,b,e⟩⟩
    exact h.elim (fun g => d (ra i a g)) (fun g => e (rb j b g))
  have iff' : Leaves G ((A ∪ B).erase c) ↔ Centre A G c ∧ Centre B G c := by
    refine ⟨fun f => ?_,fun h => glue_leaves sep (fa h.1) (fb h.2)⟩
    obtain ⟨ca,cb⟩ := mem_inter.mp (by rw [inter];simp : c ∈ A ∩ B)
    exact ⟨of_not_not fun no => noncentre_remains sym loop ca da no
      (fun T s => f T (s.trans (erase_subset_erase _ subset_union_left))),
      of_not_not fun no => noncentre_remains sym loop cb db no
      (fun T s => f T (s.trans (erase_subset_erase _ subset_union_right)))⟩
  rw [← iff']
  exact glued_boundary sym loop inter sep ha hb da db ex

theorem example_linear :
    LinearGrowth Example.G Example.X ∧
    (∀ k : ℕ, 1 ≤ k → Graph.Universal Example.X Example.G k (2*k)) ∧
    ¬ ∃ r M, Back Example.X Example.G r M := by
  obtain ⟨n,m⟩ := Example.size
  obtain ⟨h,t⟩ := no_clear Example.sym Example.loop (by omega : 4 ≤ Example.X.card)
    (by omega) Example.blocked
  refine ⟨h,t,?_⟩
  rintro ⟨l,p,f⟩
  rcases shape Example.sym Example.loop (by omega) (by omega) f with e|⟨a,x,b,y,z,g,_⟩
  · exact Example.no_apex e
  exact Example.blocked ⟨a,x,b,y,z,g⟩

end Rainbow.Overlap
