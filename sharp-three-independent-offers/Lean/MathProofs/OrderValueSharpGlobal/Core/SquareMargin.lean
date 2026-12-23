import MathProofs.OrderValueSharpGlobal.Core.LocalIntervalBase
namespace OrderValue

theorem baseline_square_identity {a k : ℝ} (hk : 0 < 16-9*k) (ha : a < 2)
    (hid : (8-k)^2 = 24*k*(16-9*k)) :
    (9*a^2*k - 16*a^2 - 2*a*k + 16*a - 24*k)/(4*(2-a)) =
    -(16-9*k)*(a-(8-k)/(16-9*k))^2/(4*(2-a)) := by
  congr 1
  have H : (16-9*k)*(9*a^2*k - 16*a^2 - 2*a*k + 16*a - 24*k) =
       -((16-9*k)*a-(8-k))^2 := by linear_combination hid
  apply (mul_left_cancel₀ hk.ne')
  rw [H]
  field_simp [hk.ne']
  ring

theorem candidate_baseline_margin {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 2) :
    let k := (200-16*Real.sqrt 102)/217
    let opt := (8-k)/(16-9*k)
    (9*a^2*k - 16*a^2 - 2*a*k + 16*a - 24*k)/(4*(2-a)) ≤
      -(14/8)*(a-opt)^2 := by
  dsimp only
  let k := (200-16*Real.sqrt 102)/217
  have K := candidate_k_interval
  change 1769950275/10000000000 ≤ k ∧ k ≤ 1769950277/10000000000 at K
  have hk : 0 < 16-9*k := by linarith [K.2]
  have hid : (8-k)^2 = 24*k*(16-9*k) := by
    have hs : (Real.sqrt (102 : ℝ))^2 = 102 := Real.sq_sqrt (by norm_num)
    dsimp [k]
    linear_combination (256 / 217 : ℝ) * hs
  change (9*a^2*k - 16*a^2 - 2*a*k + 16*a - 24*k)/(4*(2-a)) ≤
      -(14/8)*(a-(8-k)/(16-9*k))^2
  rw [baseline_square_identity hk ha1 hid]
  apply (div_le_iff₀ (show 0 < 4*(2-a) by linarith)).2
  have H : -(16-9*k) ≤ -(14/8 : ℝ)*(4*(2-a)) := by linarith [K.2]
  convert mul_le_mul_of_nonneg_right H (sq_nonneg (a-(8-k)/(16-9*k))) using 1 <;> ring

theorem candidate_opt_interval :
    let k := (200-16*Real.sqrt 102)/217
    (542998588 : ℝ)/1000000000 ≤ (8-k)/(16-9*k) ∧
      (8-k)/(16-9*k) ≤ 542998590/1000000000 := by
  dsimp only
  let k := (200-16*Real.sqrt 102)/217
  have K := candidate_k_interval
  change 1769950275/10000000000 ≤ k ∧ k ≤ 1769950277/10000000000 at K
  have hk : 0 < 16-9*k := by linarith [K.2]
  change (542998588 : ℝ)/1000000000 ≤ (8-k)/(16-9*k) ∧
      (8-k)/(16-9*k) ≤ 542998590/1000000000
  constructor
  · apply (le_div_iff₀ hk).2
    linarith [K.1,K.2]
  · apply (div_le_iff₀ hk).2
    linarith [K.1,K.2]

#print axioms candidate_baseline_margin
#print axioms candidate_opt_interval
end OrderValue
