import Rainbow.Roots

/-! A converse for the order and final-segment test, with no density assumption. -/
namespace Rainbow.Overlap
open Finset Graph Defect
variable {W : Type*} [DecidableEq W] {G : W → W → Prop} {S X : Finset W} {b : W}

/-- If the leaf supplied by the definition is the protected vertex,
remove it and protect its sole neighbour instead. -/
private lemma spare_leaf (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i) (forest : Leaves G S)
    (other : ∃ i ∈ S, i ≠ b) :
    ∃ i ∈ S, i ≠ b ∧ ∀ j ∈ S, ∀ k ∈ S, G i j → G i k → j = k := by
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    obtain ⟨w,hw,dw⟩ := other
    obtain ⟨x,hx,one⟩ := forest S Subset.rfl ⟨w,hw⟩
    by_cases d : x = b
    · subst x
      let T := S.erase b
      have sub : T ⊆ S := erase_subset ..
      have tw : w ∈ T := mem_erase.mpr ⟨dw,hw⟩
      have rest : Leaves G T := fun U p => forest U (p.trans sub)
      by_cases e : ∃ p ∈ T, G b p
      · obtain ⟨p,hp,bp⟩ := e
        by_cases another : ∃ q ∈ T, q ≠ p
        · obtain ⟨v,hv,dv,leaf⟩ := ih T (erase_ssubset hx) rest another
          have keep (i) (hi : i ∈ S) (vi : G v i) : i ∈ T := by
            refine mem_erase.mpr ⟨?_,hi⟩
            rintro rfl
            exact dv (one _ (sub hv) _ (sub hp) (sym _ _ vi) bp)
          exact ⟨v,sub hv,(mem_erase.mp hv).1,fun i hi j hj g h =>
            leaf i (keep i hi g) j (keep j hj h) g h⟩
        refine ⟨p,sub hp,(mem_erase.mp hp).1,?_⟩
        intro i hi j hj pi pj
        have h (u) (hu : u ∈ S) : u = b ∨ u = p := by
          by_cases k : u = b
          · exact .inl k
          exact .inr (of_not_not fun l => another ⟨u,mem_erase.mpr ⟨k,hu⟩,l⟩)
        rcases h i hi with rfl|rfl <;> rcases h j hj with rfl|rfl
        · rfl
        · exact (loop _ pj).elim
        · exact (loop _ pi).elim
        · rfl
      obtain ⟨v,hv,leaf⟩ := rest T Subset.rfl ⟨w,tw⟩
      have keep (i) (hi : i ∈ S) (vi : G v i) : i ∈ T := by
        refine mem_erase.mpr ⟨?_,hi⟩
        rintro rfl
        exact e ⟨v,hv,sym _ _ vi⟩
      exact ⟨v,sub hv,(mem_erase.mp hv).1,fun i hi j hj g h =>
        leaf i (keep i hi g) j (keep j hj h) g h⟩
    exact ⟨x,hx,d,one⟩

/-- A forest can be peeled with the requested vertex last when it is present. -/
private lemma forest_order (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (forest : Leaves G S) (b : W) :
    ∃ r : W → ℕ, (∀ i, r i ≤ S.card) ∧ (b ∈ S → ∀ i ∈ S, r i ≤ r b) ∧
      ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, r i ≤ r j → r i ≤ r k → G i j → G i k → j = k := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases other : ∃ i ∈ S, i ≠ b
    · obtain ⟨x,hx,d,one⟩ := spare_leaf sym loop forest other
      let T := S.erase x
      have sub : T ⊆ S := erase_subset ..
      have c : T.card + 1 = S.card := card_erase_add_one hx
      obtain ⟨r,lim,last,rule⟩ :=
        ih T (erase_ssubset hx) (fun U p => forest U (p.trans sub))
      let R := fun i => if i = x then 0 else r i + 1
      refine ⟨R,fun i => ?_,?_,?_⟩
      · have := lim i
        unfold R
        split <;> omega
      · intro hb i hi
        by_cases e : i = x
        · simp [R,e]
        simpa [R,e,d.symm] using last (mem_erase.mpr ⟨d.symm,hb⟩) i (mem_erase.mpr ⟨e,hi⟩)
      intro i hi j hj k hk h g e f
      by_cases q : i = x
      · subst i
        exact one _ hj _ hk e f
      have jx : j ≠ x := by rintro rfl; simp [R,q] at h
      have kx : k ≠ x := by rintro rfl; simp [R,q] at g
      exact rule i (mem_erase.mpr ⟨q,hi⟩) j (mem_erase.mpr ⟨jx,hj⟩) k (mem_erase.mpr ⟨kx,hk⟩)
        (by simpa [R,q,jx] using h) (by simpa [R,q,kx] using g) e f
    have single (i) (hi : i ∈ S) : i = b := of_not_not fun e => other ⟨i,hi,e⟩
    exact ⟨fun _ => 0,fun _ => Nat.zero_le _,fun _ _ _ => le_rfl,
      fun _ _ i hi j hj _ _ _ _ => (single _ hi).trans (single _ hj).symm⟩

private lemma build_apex (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (p : Apex G X) : ∃ r M, Back X G r M := by
  obtain ⟨a,_,forest⟩ := p
  obtain ⟨f,lim,_,rule⟩ := forest_order sym loop forest a
  let r := fun i => if i = a then (X.erase a).card + 1 else f i
  have less (i) (d : i ≠ a) : r i < r a := by simpa [r,d] using Nat.lt_succ_of_le (lim i)
  refine ⟨r,fun _ y => y = a,⟨⟨fun _ _ _ _ => id,?_⟩,?_⟩⟩
  · intro i hi j hj k hk h g e f' d
    have ia : i ≠ a := by
      rintro rfl
      exact not_lt_of_ge h (less _ (fun t => loop _ (t ▸ e)))
    refine ⟨fun _ => ia,?_⟩
    by_cases ja : j = a
    · exact .inl ⟨ja,fun v => d (ja.trans v.symm)⟩
    by_cases ka : k = a
    · exact .inr ⟨ka,ja⟩
    exact (d (rule i (mem_erase.mpr ⟨ia,hi⟩) j (mem_erase.mpr ⟨ja,hj⟩) k
      (mem_erase.mpr ⟨ka,hk⟩) (by simpa [r,ia,ja] using h)
      (by simpa [r,ia,ka] using g) e f')).elim
  rintro _ _ v rfl no
  exact less v no

private lemma build_branches (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (p : RootCut G X) : ∃ r M, Back X G r M := by
  obtain ⟨a,_,b,_,e,thin,U,h⟩ := p
  have d : a ≠ b := fun eq => loop _ (eq ▸ e)
  let T := (X.erase a).erase b
  let V := T \ U
  have ta (i) (hi : i ∈ T) : i ≠ a := (mem_erase.mp (mem_erase.mp hi).2).1
  have tb (i) (hi : i ∈ T) : i ≠ b := (mem_erase.mp hi).1
  have into (i) (hi : i ∈ X) (ia : i ≠ a) (ib : i ≠ b) : i ∈ T :=
    mem_erase.mpr ⟨ib,mem_erase.mpr ⟨ia,hi⟩⟩
  have vf : Leaves G V := fun D sub => thin D (sub.trans sdiff_subset)
  obtain ⟨f,flim,last,first⟩ := forest_order sym loop h.forest b
  obtain ⟨g,glim,_,second⟩ := forest_order sym loop vf a
  let N := (insert b U).card + 1
  let B := N + V.card + 1
  let r := fun i => if i = a then B+1 else if i = b then B else if i ∈ U then f i else N+g i
  let M := fun i j => j = a ∨ j = b ∧ i ∉ U
  have ra : r a = B + 1 := by simp [r]
  have rb : r b = B := by simp [r,d.symm]
  have ru (i) (hi : i ∈ U) : r i = f i := by simp [r,hi,ta i (h.sub hi),tb i (h.sub hi)]
  have rv (i) (hi : i ∈ V) : r i = N + g i := by
    obtain ⟨it,iu⟩ := mem_sdiff.mp hi
    simp [r,iu,ta _ it,tb _ it]
  have before (i) (hi : i ∈ U) : r i < N := by
    rw [ru i hi]
    exact Nat.lt_succ_of_le (flim i)
  have after (i) (hi : i ∉ U) : N ≤ r i := by
    simp only [r,if_neg hi]
    unfold B
    split_ifs <;> omega
  have low (i) (ia : i ≠ a) (ib : i ≠ b) : r i < r b := by
    rw [rb]
    by_cases iu : i ∈ U
    · exact (before i iu).trans_le (by unfold B;omega)
    simp only [r,if_neg ia,if_neg ib,if_neg iu,B]
    have := glim i
    omega
  have high (i) (ia : i ≠ a) : r i < r a := by
    by_cases ib : i = b
    · rw [ib,rb,ra];omega
    exact (low _ ia ib).trans (by rw [rb,ra];omega)
  have mono : ∀ i j y, r i ≤ r j → M i y → M j y := by
    rintro i j y le (h'|⟨yb,hi⟩)
    · exact .inl h'
    exact .inr ⟨yb,fun hj => not_lt_of_ge ((after i hi).trans le) (before j hj)⟩
  have final : ∀ i u v, M i u → ¬ M i v → r v < r u := by
    rintro i u v m n
    have va : v ≠ a := fun h' => n (.inl h')
    rcases m with rfl | ⟨rfl,nu⟩
    · exact high _ va
    exact low _ va (fun h' => n (.inr ⟨h',nu⟩))
  refine ⟨r,M,⟨⟨mono,?_⟩,final⟩⟩
  intro i hi j hj k hk lj lk ij ik ne
  have ia : i ≠ a := by
    rintro rfl
    exact not_lt_of_ge lj (high _ (fun e' => loop _ (e' ▸ ij)))
  have ib : i ≠ b := by
    rintro rfl
    have only (y) (g' : G i y) (ly : r i ≤ r y) : y = a :=
      of_not_not fun ya => not_lt_of_ge ly (low _ ya (fun e' => loop _ (e' ▸ g')))
    exact ne ((only j ij lj).trans (only k ik lk).symm)
  have ti := into i hi ia ib
  refine ⟨fun _ m => m.elim ia (fun t => ib t.1),?_⟩
  by_cases iu : i ∈ U
  · have step (y) (hy : y ∈ X) (ly : r i ≤ r y) (edge : G i y) (no : ¬ M i y) :
        y ∈ insert b U ∧ f i ≤ f y := by
      by_cases yb : y = b
      · subst y
        exact ⟨mem_insert_self ..,last (mem_insert_self ..) _ (mem_insert_of_mem iu)⟩
      have ty := into _ hy (fun t => no (.inl t)) yb
      have yu := h.closed _ iu _ ty edge
      rw [ru i iu,ru y yu] at ly
      exact ⟨mem_insert_of_mem yu,ly⟩
    have only (y) (m : M i y) : y = a := m.resolve_right (fun u => u.2 iu)
    by_cases mj : M i j
    · exact .inl ⟨mj,fun mk => ne ((only _ mj).trans (only _ mk).symm)⟩
    by_cases mk : M i k
    · exact .inr ⟨mk,mj⟩
    obtain ⟨sj,fj⟩ := step j hj lj ij mj
    obtain ⟨sk,fk⟩ := step k hk lk ik mk
    exact (ne (first _ (mem_insert_of_mem iu) _ sj _ sk fj fk ij ik)).elim
  have vi : i ∈ V := mem_sdiff.mpr ⟨ti,iu⟩
  have step (y) (hy : y ∈ X) (ly : r i ≤ r y) (edge : G i y) (no : ¬ M i y) :
      y ∈ V ∧ g i ≤ g y := by
    have ty := into _ hy (fun t => no (.inl t)) (fun t => no (.inr ⟨t,iu⟩))
    have vy : y ∈ V := mem_sdiff.mpr ⟨ty,fun u => iu (h.closed _ u _ ti (sym _ _ edge))⟩
    rw [rv i vi,rv y vy] at ly
    exact ⟨vy,Nat.le_of_add_le_add_left ly⟩
  have diff (mj : M i j) (mk : M i k) : False := by
    rcases mj with rfl|⟨rfl,_⟩ <;> rcases mk with rfl|⟨rfl,_⟩
    · exact ne rfl
    · exact iu (h.joint _ ti ij ik)
    · exact iu (h.joint _ ti ik ij)
    exact ne rfl
  by_cases mj : M i j
  · exact .inl ⟨mj,diff mj⟩
  by_cases mk : M i k
  · exact .inr ⟨mk,mj⟩
  obtain ⟨sj,gj⟩ := step j hj lj ij mj
  obtain ⟨sk,gk⟩ := step k hk lk ik mk
  exact (ne (second _ vi _ sj _ sk gj gk ij ik)).elim

/-- The structural certificate suffices for the final-segment test,
even without the density condition used to recover it from the test. -/
theorem build_back (sym : ∀ i j, G i j → G j i) (loop : ∀ i, ¬ G i i)
    (p : Apex G X ∨ RootCut G X) : ∃ r M, Back X G r M :=
  p.elim (build_apex sym loop) (build_branches sym loop)

end Rainbow.Overlap

