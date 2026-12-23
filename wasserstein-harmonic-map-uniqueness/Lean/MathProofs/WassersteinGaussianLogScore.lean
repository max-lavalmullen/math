import MathProofs.WassersteinGaussianConvolutionDerivative

/-! The exact log-heat-density derivative is the negative displacement
from the posterior latent mean divided by twice the heat time. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussian_log_score {s : ℝ≥0} (hs : s ≠ 0) {q : ℕ}
    (μ : Measure (Fin q → ℝ)) [IsProbabilityMeasure μ] (z : Fin q → ℝ) (j : Fin q)
    (hJ : Integrable (fun y : Fin q → ℝ ↦ y j) μ) :
    HasDerivAt (fun t ↦ Real.log
      (observationDensity (gaussianHeatObservation s hs) μ (Function.update z j t)))
      (-(z j - observationPredictor (gaussianHeatObservation s hs) μ (fun y ↦ y j) z) /
        (2 * (s : ℝ))) (z j) := by
  classical
  let G (y : Fin q → ℝ) := gaussianHeatDensity s (y,z)
  let ρ : ℝ := ∫ y, G y ∂μ
  let J : ℝ := ∫ y, G y * y j ∂μ
  let C : ℝ := (Real.sqrt (2 * Real.pi * (2 * (s : ℝ))))⁻¹ ^ q
  have hm : Measurable G :=
    (gaussianHeatDensity_measurable s q).comp (measurable_id.prodMk measurable_const)
  have hG : Integrable G μ := by
    apply (integrable_const C).mono' hm.aestronglyMeasurable
    refine Eventually.of_forall (fun y ↦ ?_)
    change |G y| ≤ C
    rw [abs_of_nonneg (gaussianHeatDensity_nonneg _ _)]
    exact gaussianHeatDensity_uniform _ _ _
  have hGY : Integrable (fun y ↦ G y * y j) μ := by
    apply (hJ.abs.const_mul C).mono' (hm.mul (measurable_pi_apply j)).aestronglyMeasurable
    refine Eventually.of_forall (fun y ↦ ?_)
    change |G y * y j| ≤ C * |y j|
    rw [abs_mul, abs_of_nonneg (gaussianHeatDensity_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (gaussianHeatDensity_uniform _ _ _) (abs_nonneg _)
  have hρ : 0 < ρ := gaussianMass_positive hs μ z
  have hlin : (∫ y, -(z j-y j) / (2 * (s : ℝ)) * G y ∂μ) =
      (J - z j * ρ) / (2 * (s : ℝ)) := by
    have H (y : Fin q → ℝ) : -(z j-y j) / (2 * (s : ℝ)) * G y =
        (G y * y j - z j * G y) / (2 * (s : ℝ)) := by ring
    simp_rw [H]
    rw [integral_div,integral_sub hGY (hG.const_mul _),integral_const_mul]
  have H := (gaussian_convolution_hasDerivAt_target hs μ z j).log (by
    rw [Function.update_eq_self]
    exact hρ.ne')
  rw [Function.update_eq_self] at H
  change HasDerivAt _ (-(z j - J / ρ) / (2 * (s : ℝ))) (z j)
  change HasDerivAt _ ((∫ y, -(z j-y j) / (2 * (s : ℝ)) * G y ∂μ) / ρ) (z j) at H
  rw [hlin] at H
  convert H using 1
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  field_simp [hsR, hρ.ne'] <;> ring <;> simp

#print axioms gaussian_log_score
end
end WassersteinHarmonicMapUniqueness
