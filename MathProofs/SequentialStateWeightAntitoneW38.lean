import MathProofs.SequentialGaussianHalfLine

/-! For a trial strength at least the informative atom, the true
state-error test is worst at the lowest mixture weight. -/
open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1200000

private theorem tanh_le_tanh_w38 {x y : ℝ} (h : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  simp only [Real.tanh_eq_sinh_div_cosh]
  apply (div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)).2
  have h₀ := Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr h)
  rw [Real.sinh_sub] at h₀
  linarith only [h₀]

private theorem saddle_le_oracle_on_pos_w38 {a b w s z : ℝ}
    (hb : 0 ≤ b) (hab : b ≤ a) (hw : w ∈ Ioo 0 1) (hz : 0 ≤ z) :
    saddleForecast b w s z ≤ gaussianOracle a s z := by
  let t := b*Real.sqrt s*z
  have ht : 0 ≤ t := mul_nonneg (mul_nonneg hb (Real.sqrt_nonneg _)) hz
  let E := (1-w)/w*Real.exp (b^2*s/2)
  have hE : 0 ≤ E := mul_nonneg (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le) (Real.exp_pos _).le
  have hC : 0 < Real.cosh t := Real.cosh_pos _
  have hD : 0 < 2*(Real.cosh t+E) := by linarith only [hC,hE]
  have hS := Real.sinh_nonneg_iff.mpr ht
  have h₀ : saddleForecast b w s z ≤ Real.tanh t/2 := by
    change Real.sinh t/(2*(Real.cosh t+E)) ≤ Real.tanh t/2
    rw [Real.tanh_eq_sinh_div_cosh, div_div]
    exact div_le_div_of_nonneg_left hS (by positivity) (by linarith only [hE])
  have ht' : t ≤ a*Real.sqrt s*z :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _)) hz
  change saddleForecast b w s z ≤ Real.tanh (a*Real.sqrt s*z)/2
  exact h₀.trans (div_le_div_of_nonneg_right (tanh_le_tanh_w38 ht') (by norm_num))

private theorem saddle_mono_weight_on_pos_w38 {b s z l r : ℝ}
    (hb : 0 ≤ b) (hz : 0 ≤ z) (hl : l ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1) (hlr : l ≤ r) :
    saddleForecast b l s z ≤ saddleForecast b r s z := by
  let t := b*Real.sqrt s*z
  have hS : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr
    (mul_nonneg (mul_nonneg hb (Real.sqrt_nonneg _)) hz)
  let E (w : ℝ) := (1-w)/w*Real.exp (b^2*s/2)
  have hE {w : ℝ} (hw : w ∈ Ioo 0 1) : 0 ≤ E w :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le) (Real.exp_pos _).le
  have hC : 0 < Real.cosh t := Real.cosh_pos _
  have hD : 0 < 2*(Real.cosh t+E r) := by linarith only [hC,hE hr]
  have hrle : (1-r)/r ≤ (1-l)/l := by
    apply (div_le_div_iff₀ hr.1 hl.1).2
    linarith only [hlr, show (1-r)*l - (1-l)*r = l-r by ring]
  have hEl : E r ≤ E l := mul_le_mul_of_nonneg_right hrle (Real.exp_pos _).le
  change Real.sinh t/(2*(Real.cosh t+E l)) ≤ Real.sinh t/(2*(Real.cosh t+E r))
  exact div_le_div_of_nonneg_left hS hD (by linarith only [hEl])

theorem saddleStateError_antitone_weight_w38 {a b l r : ℝ}
    (hb : 0 ≤ b) (hab : b ≤ a) (hl : l ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1) (hlr : l ≤ r) :
    saddleStateError a b r ≤ saddleStateError a b l := by
  apply intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_saddleStateErrorDate a b r hr) (intervalIntegrable_saddleStateErrorDate a b l hl)
  intro s hs
  simp only [saddleStateErrorDate_eq_joint a b r s hr,saddleStateErrorDate_eq_joint a b l s hl]
  change (∫ z, jointSaddleStateErrorKernel a b r s z) ≤ ∫ z, jointSaddleStateErrorKernel a b l s z
  rw [integral_even_eq_two_pos (jointSaddleStateErrorKernel_integrable a b r s hr)
    (jointSaddleStateErrorKernel_even a b r s),
    integral_even_eq_two_pos (jointSaddleStateErrorKernel_integrable a b l s hl)
    (jointSaddleStateErrorKernel_even a b l s)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply setIntegral_mono_on
    (jointSaddleStateErrorKernel_integrable a b r s hr).integrableOn
    (jointSaddleStateErrorKernel_integrable a b l s hl).integrableOn measurableSet_Ioi
  intro z hz
  have hrl := saddle_mono_weight_on_pos_w38 hb (le_of_lt hz) hl hr hlr (s:=s)
  have hro := saddle_le_oracle_on_pos_w38 hb hab hr (le_of_lt hz) (s:=s)
  have hD := pow_le_pow_left₀ (sub_nonneg.mpr hro) (sub_le_sub_left hrl _) 2
  let p := phi (z-a*Real.sqrt s)
  let q := phi (z+a*Real.sqrt s)
  obtain ⟨_,ho⟩ := gaussian_joint_oracle a s z hs.1
  change gaussianOracle a s z = weightedMean p q (1/2) (-1/2) at ho
  rw [ho] at hD
  have hp : 0 < p := phi_pos _
  have hq : 0 < q := phi_pos _
  unfold jointSaddleStateErrorKernel
  change (p*(1/2-saddleForecast b r s z)^2+q*(-(1:ℝ)/2-saddleForecast b r s z)^2)/2 ≤
    (p*(1/2-saddleForecast b l s z)^2+q*(-(1:ℝ)/2-saddleForecast b l s z)^2)/2
  rw [weighted_square_decomposition _ _ _ _ _ (add_pos hp hq).ne',
    weighted_square_decomposition _ _ _ _ _ (add_pos hp hq).ne']
  exact div_le_div_of_nonneg_right (add_le_add_left (mul_le_mul_of_nonneg_left hD (add_pos hp hq).le) _) (by norm_num)

#print axioms saddleStateError_antitone_weight_w38
end
end MathProofs.SequentialRobustLearning
