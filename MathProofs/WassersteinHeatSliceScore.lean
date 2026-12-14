import MathProofs.WassersteinGaussianUniformTails
import MathProofs.WassersteinGaussianFisher

/-! Gaussian posterior score has a uniform linear envelope on positive
heat-time slices, even when the unsmoothed law is singular. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussian_posterior_coordinate_bounded {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ] {R : ℝ}
    (hu : ∀ᵐ y ∂μ, heatNormSq y ≤ R) (j : Fin q) (z : HeatCoord q) :
    |observationPredictor (gaussianHeatObservation s hs) μ (fun y ↦ y j) z| ≤ Real.sqrt R := by
  let G (y : HeatCoord q) := gaussianHeatDensity s (y,z)
  let K := (Real.sqrt (2 * Real.pi * (2 * (s : ℝ))))⁻¹ ^ q
  have hm : Measurable G := (gaussianHeatDensity_measurable s q).comp (measurable_id.prodMk measurable_const)
  have hi : Integrable G μ := (integrable_const K).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ by
      change |G y| ≤ K
      rw [abs_of_nonneg (gaussianHeatDensity_nonneg s (y,z))]
      exact gaussianHeatDensity_uniform s y z)
  have hY : ∀ᵐ y ∂μ, |y j| ≤ Real.sqrt R := by
    filter_upwards [hu] with y hy
    have h : (y j)^2 ≤ R := (Finset.single_le_sum (fun i _ ↦ sq_nonneg (y i))
      (Finset.mem_univ j)).trans hy
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt h
  have hB : ∀ᵐ y ∂μ, ‖G y * y j‖ ≤ G y * Real.sqrt R := by
    filter_upwards [hY] with y hy
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (gaussianHeatDensity_nonneg s (y,z))]
    exact mul_le_mul_of_nonneg_left hy (gaussianHeatDensity_nonneg s (y,z))
  have hsp : 0 < ∫ y, G y ∂μ := gaussianMass_positive hs μ z
  change |(∫ y, G y * y j ∂μ)/(∫ y, G y ∂μ)| ≤ Real.sqrt R
  rw [abs_div,abs_of_pos hsp,div_le_iff₀ hsp,mul_comm (Real.sqrt R),← integral_mul_const]
  exact (norm_integral_le_of_norm_le (hi.mul_const (Real.sqrt R)) hB)

theorem gaussian_score_linear_bound {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0) {a R : ℝ}
    (ha : 0 < a) (has : a ≤ (s:ℝ)) (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]
    (hu : ∀ᵐ y ∂μ, heatNormSq y ≤ R) (j : Fin q) (z : HeatCoord q) :
    |gaussianObservedScore hs μ j z| ≤ (|z j| + Real.sqrt R)/(2*a) := by
  have hs' : 0 < 2*(s:ℝ) := by linarith
  have ha' : 0 < 2*a := by positivity
  let M := observationPredictor (gaussianHeatObservation s hs) μ (fun y ↦ y j) z
  have hM : |M| ≤ Real.sqrt R := gaussian_posterior_coordinate_bounded hs μ hu j z
  change |(2*(s:ℝ))⁻¹ * (M-z j)| ≤ _
  rw [abs_mul,abs_of_pos (inv_pos.mpr hs'),mul_comm, ← div_eq_mul_inv]
  have H : |M-z j| ≤ |z j| + Real.sqrt R := by
    have h := abs_sub_le M 0 (z j)
    rw [sub_zero,zero_sub,abs_neg,add_comm] at h
    exact h.trans (add_le_add_left hM _)
  refine (div_le_div_of_nonneg_right H hs'.le).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) ha' (by linarith)

#print axioms gaussian_posterior_coordinate_bounded
#print axioms gaussian_score_linear_bound
end
end WassersteinHarmonicMapUniqueness
