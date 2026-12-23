import MathProofs.SequentialRelativeEntropySmoothResidualW34
import MathProofs.SequentialGaussianStateError

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 2000000

theorem riskMixPositive_unit {b w u z : ℝ} (hw : w ∈ Ioo 0 1) :
    riskMixPositive b w u z ∈ Icc 0 1 := by
  let L := gapLikelihood b u z
  have hL := gapLikelihood_pos b u z
  have hm := gapMix_pos hw hL
  change w*L/gapMix w L ∈ Icc (0:ℝ) 1
  constructor
  · exact div_nonneg (mul_nonneg hw.1.le hL.le) hm.le
  · apply (div_le_one hm).mpr
    unfold gapMix
    linarith only [hw.2]

theorem riskMixRatio_sq_le_positive {b w u z : ℝ} (hw : w ∈ Ioo 0 1) :
    (riskMixRatio b w u z)^2 ≤ riskMixPositive b w u z := by
  let L := gapLikelihood b u z
  let S := gapLikelihoodOdd b u z
  have hL := gapLikelihood_pos b u z
  have hm := gapMix_pos hw hL
  have hc := Real.cosh_sq_sub_sinh_sq (b*u*z)
  have hLS : S^2 ≤ L^2 := by
    unfold S L gapLikelihood gapLikelihoodOdd
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left (by linarith only [hc]) (sq_nonneg _)
  have hP := riskMixPositive_unit (b:=b) (u:=u) (z:=z) hw
  have hP₂ : (riskMixRatio b w u z)^2 ≤ (riskMixPositive b w u z)^2 := by
    change (w*S/gapMix w L)^2 ≤ (w*L/gapMix w L)^2
    rw [div_pow,div_pow,mul_pow,mul_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLS (sq_nonneg w)) (sq_nonneg _)
  exact hP₂.trans (by nlinarith only [mul_nonneg hP.1 (sub_nonneg.mpr hP.2)])

def negShiftStateJet (a b w u z : ℝ) : ℝ :=
  let t := z+a*u
  let F := riskMixRatio b w u t
  let P := riskMixPositive b w u t
  b*u^3*(1-F)*(P-F^2)

/-- After translating the observation by the true mean, the negative state
risk derivative is pointwise nonnegative rather than the difference of
signed Gaussian density derivatives. -/
theorem shiftedStateLoss_hasDerivAt {a b w u z : ℝ} (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1) :
    HasDerivAt (fun x ↦ 2*u*(1/2-saddleForecast b w (u^2) (z+x*u))^2)
      (-negShiftStateJet a b w u z) a := by
  let t := z+a*u
  have ha : HasDerivAt (fun x : ℝ ↦ z+x*u) u a := by
    simpa [add_comm] using ((hasDerivAt_id a).mul_const u).const_add z
  have h := ((riskMixRatio_obs_deriv (b:=b) (u:=u) (z:=t) hw).comp a ha).div_const 2
  have hR := ((((hasDerivAt_const a (1/2:ℝ)).sub h).pow 2).const_mul (2*u))
  convert hR using 1
  · funext x
    rw [saddleForecast_riskMixRatio hu hw]
    simp only [Function.comp_apply,Pi.div_apply,Pi.sub_apply,Pi.pow_apply]
  · simp only [negShiftStateJet,Function.comp_apply,Pi.div_apply,Pi.sub_apply,Pi.pow_apply]
    norm_num [t]
    ring

theorem negShiftStateJet_bounds {a b w u z : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1) :
    negShiftStateJet a b w u z ∈ Icc 0 (2*b*u^3) := by
  let t := z+a*u
  let F := riskMixRatio b w u t
  let P := riskMixPositive b w u t
  have hP := riskMixPositive_unit (b:=b) (u:=u) (z:=t) hw
  have hq := riskMixRatio_sq_le_positive (b:=b) (u:=u) (z:=t) hw
  have hR := saddleForecast_bounded b w (u^2) t hw
  rw [saddleForecast_riskMixRatio hu hw] at hR
  change -(1:ℝ)/2 ≤ F/2 ∧ F/2 ≤ 1/2 at hR
  have hl : 0 ≤ 1-F := by linarith only [hR.2]
  have hu' : 1-F ≤ 2 := by linarith only [hR.1]
  have hA : 0 ≤ b*u^3 := by positivity
  have hB : 0 ≤ P-F^2 := sub_nonneg.mpr hq
  have hC : P-F^2 ≤ 1 := by linarith only [hP.2,sq_nonneg F]
  change b*u^3*(1-F)*(P-F^2) ∈ Icc 0 (2*b*u^3)
  constructor
  · exact mul_nonneg (mul_nonneg hA hl) hB
  · calc
      _ ≤ (b*u^3*2)*1 := mul_le_mul (mul_le_mul_of_nonneg_left hu' hA) hC hB (by positivity)
      _ = _ := by ring

#print axioms shiftedStateLoss_hasDerivAt
#print axioms negShiftStateJet_bounds
end
end MathProofs.SequentialRobustLearning
