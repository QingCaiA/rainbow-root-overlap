import Rainbow.Selection
import Rainbow.Quota
import Rainbow.TwoEmbed

/-! Quantitative forcing at two anchors. -/
namespace Rainbow.Defect
open Filter Finset Canopy

noncomputable def powerScale (k : ℕ) : ℝ := (k : ℝ) ^ ((23:ℝ)/22)

theorem powerScale_pow (k : ℕ) : powerScale k ^ 22 = (k : ℝ)^23 := by
  unfold powerScale
  rw [← Real.rpow_mul_natCast (by positivity)]
  rw [show (23:ℝ)/22 * (↑(22:ℕ):ℝ) = (↑(23:ℕ):ℝ) by norm_num,Real.rpow_natCast]

private lemma convert_bound {k t D : ℕ} (hd : 1 ≤ D) (hi : k ≤ D*t^22) :
    powerScale k ≤ ↑(D^2:ℕ)*((t^23:ℕ):ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (22:ℕ) ≠ 0) (by positivity)
  rw [powerScale_pow]
  exact_mod_cast show k^23 ≤ (D^2*t^23)^22 from calc
    _ ≤ (D*t^22)^23 := Nat.pow_le_pow_left hi _
    _ = D^23*t^506 := by ring
    _ ≤ D^44*t^506 := Nat.mul_le_mul_right _ (pow_le_pow_right₀ hd (by decide))
    _ = _ := by ring

set_option maxHeartbeats 600000 in
private lemma integral (R k : ℕ) (hr : 2 ≤ R) (hk : R*(2*(2^22*R))^22 ≤ k) :
    ∃ t : ℕ, R ≤ t ∧ R*t^22 ≤ k ∧ 2*k ≤ t^23 ∧
      powerScale k ≤ ↑((2^22*R)^2:ℕ)*((t^23:ℕ):ℝ) := by
  have ex : ∃ u : ℕ, k < R*(u+1)^22 := by
    refine ⟨k,?_⟩
    exact (Nat.lt_succ_self _).trans_le
      ((show k+1 ≤ (k+1)^22 by simpa using pow_le_pow_right₀ (by omega : 1 ≤ k+1) (by decide : 1 ≤ 22)).trans (Nat.le_mul_of_pos_left _ (by omega)))
  let t := Nat.find ex
  have h : k < R*(t+1)^22 := Nat.find_spec ex
  have lt : 2*(2^22*R) ≤ t := by
    by_contra! a
    exact not_le_of_gt h ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : t+1 ≤ 2*(2^22*R)) 22)).trans hk)
  have pos : 1 ≤ t := by omega
  have lo : R*t^22 ≤ k := by
    have e : ¬ k < R*(t-1+1)^22 := Nat.find_min ex (show t-1 < t by omega)
    rw [Nat.sub_add_cancel pos] at e
    exact not_lt.mp e
  have hi : k ≤ (2^22*R)*t^22 := by
    apply h.le.trans
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show t+1 ≤ 2*t by omega) 22)).trans_eq
      (by ring)
  refine ⟨t,by omega,lo,?_,?_⟩
  · linarith only [hi,Nat.mul_le_mul_right (t^22) lt]
  exact convert_bound (by omega) hi

theorem force_pair (d : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    ∃ n : ℕ, powerScale k ≤ (L:ℝ)*n ∧ ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c → ∃ x z, x ≠ z ∧ Supply c d x z := by
  let q := loss d + 2
  let R := 15*q + 50
  have hr : 2 ≤ R := by unfold R;omega
  refine ⟨(2^22*R)^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (R*(2*(2^22*R))^22),eventually_ge_atTop 1] with k hk pk
  obtain ⟨t,rt,lo,hi,rel⟩ := integral R k hr hk
  have pt : 1 ≤ t := by omega
  have p : 0 < t^22 := by positivity
  have z := Nat.mul_le_mul_right (t^22) hr
  obtain ⟨w,B,ws,a,small,amt⟩ := fan_distribute k (t^23) (t^22) pk hi (by omega)
  have cap : (t^23)^2/k+1 ≤ t^24 := by
    have h : (t^23)^2/k < t^24 := by
      rw [Nat.div_lt_iff_lt_mul pk]
      linarith only [Nat.mul_le_mul_left (t^24) (z.trans lo),
        (show 0 < t^46 by positivity)]
    omega
  refine ⟨_,rel,w,ws,any_budget pk w ws,?_⟩
  rintro c ⟨sc,m⟩
  have H : Caps c univ B (t^22) (t^24) :=
    ⟨sc,p,by rw [← pow_mul];exact pow_le_pow_right₀ pt (by decide),
      fun i => (m i).le.trans (Nat.mul_le_mul_left _ ((a i).trans cap)),
      fun i h => (m i).le.trans (Nat.mul_le_mul_left _ (small i h))⟩
  have hm : mass c univ B = 2 * ∑ i ∈ B, w i := by
    rw [mass_sum,mul_sum]
    exact sum_congr rfl fun i _ => m i
  rw [amt] at hm
  have q2 : 2 ≤ q := by unfold q;omega
  apply pair_supply (m := t^13) (h := q*t^21) (f := t^2) H (one_le_pow₀ pt)
  · rw [← pow_add]; exact pow_le_pow_right₀ pt (by decide)
  · rw [card_univ,Fintype.card_fin]
    linarith only [Nat.mul_le_mul_right (t^47) q2]
  · rw [show t^22 = t*t^21 by ring]
    exact Nat.mul_le_mul_right _ (by unfold R at rt;omega)
  · rw [card_univ,Fintype.card_fin,hm]
    unfold R at lo
    linarith only [Nat.mul_le_mul_right (t^22) lo,
      Nat.mul_le_mul_right (t^22) (show k ≤ 2*(k/2)+1 by omega),
      (show t^22 ≤ t^44 from pow_le_pow_right₀ pt (by decide)), (show 0 < t^44 by positivity)]
  · rw [card_univ,Fintype.card_fin]
    linarith only [Nat.mul_le_mul_right (t^23) q2, (show 0 < t^23 by positivity)]
  unfold q
  linarith only [show 0 < t^21 by positivity]

def TwoRoots {W : Type*} [DecidableEq W] (G : W → W → Prop) (S : Finset W) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ (∀ x ∈ S, G x a → G x b → False) ∧ ThinRest G S a b

/-- The distribution precedes the choice of graph and of colouring. -/
theorem force_all (s : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    ∃ n : ℕ, powerScale k ≤ (L:ℝ)*n ∧ ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c →
      ∀ (W : Type*) [DecidableEq W] (G : W → W → Prop) (S : Finset W),
        (∀ i j, G i j → G j i) → (∀ i, ¬ G i i) → TwoRoots G S → S.card ≤ s →
        Graph.Copy c S G := by
  obtain ⟨L,pos,h⟩ := force_pair (s^2)
  refine ⟨L,pos,?_⟩
  filter_upwards [h] with k hk
  obtain ⟨n,rel,w,ws,ok,hit⟩ := hk
  refine ⟨n,rel,w,ws,ok,?_⟩
  rintro c hc W _ G S sym loop ⟨a,ha,b,hb,ne,p,t⟩ small
  obtain ⟨x,z,diff,good⟩ := hit c hc
  exact two_embed hc.1 sym loop ha hb ne p t diff good (Nat.pow_le_pow_left small 2)

end Rainbow.Defect
