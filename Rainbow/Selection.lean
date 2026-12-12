import Rainbow.Profiles

namespace Rainbow.Defect
open Finset Canopy Book
open scoped Classical
set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {S Y : Finset V} {c : V → V → C} {B : Finset C} {b A m h f : ℕ}

private lemma select_one (P : V → V → Prop) (pos : 1 ≤ h)
    (size : S.card ≤ f*h) (big : 0 < Y.card)
    (lots : ∀ y ∈ Y, h ≤ count S (P y)) :
    ∃ x ∈ S, ∃ T ⊆ Y, Y.card ≤ T.card*f ∧ ∀ y ∈ T, P y x := by
  have hsum := below Y h lots
  rw [swap_count Y S P] at hsum
  have ne : S.Nonempty := by
    obtain ⟨y,hy⟩ := card_pos.mp big
    exact card_pos.mp (pos.trans ((lots _ hy).trans (card_le_card (filter_subset _ _))))
  obtain ⟨x,hx,mx⟩ := exists_max_image S (fun x => count Y (fun y => P y x)) ne
  let T := sel Y (fun y => P y x)
  refine ⟨x,hx,T,fun _ e => (mem_sel.mp e).1,?_,fun _ e => (mem_sel.mp e).2⟩
  apply Nat.le_of_mul_le_mul_right _ pos
  exact (hsum.trans (times S T.card mx)).trans
    ((Nat.mul_le_mul_right T.card size).trans_eq (by ring))

private lemma select_two (P : V → V → Prop) (pos : 1 ≤ h)
    (size : S.card ≤ f*h) (big : 0 < Y.card)
    (lots : ∀ y ∈ Y, 2*h ≤ count S (P y)) :
    ∃ x ∈ S, ∃ z ∈ S, x ≠ z ∧ ∃ T ⊆ Y, Y.card ≤ T.card*f^2 ∧ ∀ y ∈ T, P y x ∧ P y z := by
  obtain ⟨x,hx,T,sub,bigT,ok⟩ := select_one P pos size big
    (fun y hy => (show h ≤ 2*h by omega).trans (lots y hy))
  have tp : 0 < T.card := Nat.pos_of_mul_pos_right (big.trans_le bigT)
  obtain ⟨z,hzS,U,su,bigU,ok'⟩ := select_one (fun y z => x ≠ z ∧ P y z) pos size tp
    (fun y hy => by
      have inc : sel S (P y) ⊆ insert x (sel S fun z => x ≠ z ∧ P y z) := by
        intro z hz
        obtain ⟨sz,p⟩ := mem_sel.mp hz
        by_cases e : x = z
        · exact mem_insert.mpr (.inl e.symm)
        exact mem_insert_of_mem (mem_sel.mpr ⟨sz,e,p⟩)
      have g := (lots y (sub hy)).trans ((card_le_card inc).trans (card_insert_le _ _))
      change h ≤ (sel S fun z => x ≠ z ∧ P y z).card
      omega)
  obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_mul_pos_right (tp.trans_le bigU))
  refine ⟨x,hx,z,hzS,(ok' u hu).1,U,su.trans sub,?_,fun y hy => ⟨ok y (su hy),(ok' y hy).2⟩⟩
  exact (bigT.trans (Nat.mul_le_mul_right _ bigU)).trans_eq (by ring)

private lemma choices (y : V) (p : Diverse c S m h B y) :
    ∃ P : V → Prop, 2*h ≤ count S P ∧ (∀ x ∈ S, P x → Light c S m x y) ∧
      ∀ x ∈ S, P x → ∀ z ∈ S, P z →
      2*h ≤ count S (fun v => Light c S m v y ∧ c x y ≠ c v y ∧ c z y ≠ c v y) := by
  let E (i : C) (x : V) := Incoming c S m B y x ∧ c x y = i
  by_cases a : ∃ i ∈ B, 2*h ≤ count S (E i)
  · obtain ⟨i,hi,large⟩ := a
    refine ⟨E i,large,fun _ _ g => g.1.1,fun x _ hx z _ hz => ?_⟩
    exact (p.2 i hi).trans (smaller (fun v _ g =>
      ⟨g.1,by rw [hx.2];exact g.2.symm,by rw [hz.2];exact g.2.symm⟩))
  push_neg at a
  refine ⟨Incoming c S m B y,le_trans (by omega : 2*h ≤ 6*h) p.1,
    fun _ _ g => g.1,fun x _ hx z _ hz => ?_⟩
  let P (v : V) := Light c S m v y ∧ c x y ≠ c v y ∧ c z y ≠ c v y
  have inc : sel S (Incoming c S m B y) ⊆ sel S P ∪
      (sel S (E (c x y)) ∪ sel S (E (c z y))) := by
    intro v hv
    obtain ⟨sv,hv'⟩ := mem_sel.mp hv
    by_cases e : c x y = c v y
    · exact mem_union_right _ (mem_union_left _ (mem_sel.mpr ⟨sv,hv',e.symm⟩))
    by_cases g : c z y = c v y
    · exact mem_union_right _ (mem_union_right _ (mem_sel.mpr ⟨sv,hv',g.symm⟩))
    exact mem_union_left _ (mem_sel.mpr ⟨sv,hv'.1,e,g⟩)
  have bound := p.1.trans ((card_le_card inc).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _)))
  have ax := a _ hx.2
  have az := a _ hz.2
  change 2*h ≤ (sel S P).card
  unfold count at ax az
  omega

/-- Four averaging steps. Palettes are separated only at the selected witnesses. -/
theorem select_views (pos : 1 ≤ h) (size : S.card ≤ f*h)
    (many : h ≤ count S (Diverse c S m h B)) :
    ∃ x z v w, x ≠ z ∧ v ≠ w ∧ ∃ U ⊆ S, h ≤ U.card*f^4 ∧ Views c S U m x z v w := by
  let Y := sel S (Diverse c S m h B)
  have ok (y : V) : ∃ P : V → Prop, y ∈ Y →
      2*h ≤ count S P ∧ (∀ x ∈ S, P x → Light c S m x y) ∧
      ∀ x ∈ S, P x → ∀ z ∈ S, P z →
      2*h ≤ count S (fun v => Light c S m v y ∧ c x y ≠ c v y ∧ c z y ≠ c v y) := by
    by_cases hy : y ∈ Y
    · obtain ⟨P,p⟩ := choices _ (mem_sel.mp hy).2
      exact ⟨P,fun _ => p⟩
    exact ⟨fun _ => False,fun e => (hy e).elim⟩
  choose P hp using ok
  have yp : 0 < Y.card := pos.trans many
  obtain ⟨x,hx,z,hz,ne,T,sub,bt,matchT⟩ := select_two P pos size yp
    (fun y hy => (hp y hy).1)
  have tp : 0 < T.card := Nat.pos_of_mul_pos_right (yp.trans_le bt)
  obtain ⟨v,_,w,_,ne',U,su,bu,matchU⟩ := select_two
    (fun y v => Light c S m v y ∧ c x y ≠ c v y ∧ c z y ≠ c v y) pos size tp
    (fun y hy => (hp _ (sub hy)).2.2 _ hx (matchT _ hy).1 _ hz (matchT _ hy).2)
  refine ⟨x,z,v,w,ne,ne',U,fun _ e => (mem_sel.mp (sub (su e))).1,?_,?_,?_,?_⟩
  · exact (many.trans (bt.trans (Nat.mul_le_mul_right _ bu))).trans_eq (by ring)
  · rintro _ (rfl|rfl) y hy
    · exact (hp y (sub (su hy))).2.1 _ hx (matchT y (su hy)).1
    exact (hp y (sub (su hy))).2.1 _ hz (matchT y (su hy)).2
  · rintro _ (rfl|rfl) y hy
    · exact (matchU _ hy).1.1
    exact (matchU _ hy).2.1
  rintro _ (rfl|rfl) _ (rfl|rfl) y hy
  · exact (matchU _ hy).1.2.1
  · exact (matchU _ hy).2.2.1
  · exact (matchU _ hy).1.2.2
  exact (matchU _ hy).2.2.2

theorem pair_supply {d : ℕ} (H : Caps c S B b A) (pm : 1 ≤ m)
    (hs : A ≤ m*m) (mh : S.card*(2*A) ≤ h*m*m) (hb : h ≤ b)
    (large : 15*S.card*h + 48*b*b < mass c S B)
    (size : S.card ≤ f*h) (space : loss d * m * f^4 < h) :
    ∃ x z, x ≠ z ∧ Supply c d x z := by
  obtain ⟨x,z,v,w,ne,ne',U,sub,big,views⟩ := select_views
    (Nat.zero_lt_of_lt space) size (many_diverse H pm mh hb large)
  have g : loss d * m < U.card := lt_of_mul_lt_mul_right (space.trans_le big) (Nat.zero_le _)
  rcases double_view H sub hs pm views g with a|a
  · exact ⟨x,z,ne,a⟩
  exact ⟨v,w,ne',a⟩

end Rainbow.Defect
