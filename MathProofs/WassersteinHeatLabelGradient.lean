import MathProofs.WassersteinWeightedGaussianDerivative
import MathProofs.WassersteinHeatSliceScore
import MathProofs.WassersteinEntropyHeatMoment

/-! The target derivative of the actual smoothed label is a conditional
covariance. Compact latent support controls it even far out in the
target tails, without dividing by a nonuniformly small constant. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussian_label_posterior_bounds {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]
    {h : HeatCoord q → ℝ} (hm : Measurable h) (h01 : ∀ᵐ y ∂μ, 0 ≤ h y ∧ h y ≤ 1)
    (z : HeatCoord q) :
    let k := gaussianHeatObservation s hs
    0 ≤ observationPredictor k μ h z ∧ observationPredictor k μ h z ≤ 1 := by
  intro k
  let G (y : HeatCoord q) := gaussianHeatDensity s (y,z)
  have mG : Measurable G :=
    (gaussianHeatDensity_measurable s q).comp (measurable_id.prodMk measurable_const)
  have hP : 0 < ∫ y, G y ∂μ := gaussianMass_positive hs μ z
  let C := (Real.sqrt (2 * Real.pi * (2 * (s : ℝ))))⁻¹ ^ q
  have hi : Integrable G μ := (integrable_const C).mono' mG.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ by
      change |G y| ≤ C
      rw [abs_of_nonneg (gaussianHeatDensity_nonneg s (y,z))]
      exact gaussianHeatDensity_uniform s y z)
  have hG (y : HeatCoord q) : 0 ≤ G y := gaussianHeatDensity_nonneg s (y,z)
  have hN : 0 ≤ ∫ y, G y * h y ∂μ := integral_nonneg_of_ae
    (h01.mono fun y hy ↦ mul_nonneg (hG y) hy.1)
  have hQ : Integrable (fun y ↦ G y * h y) μ :=
    hi.mono' (mG.mul hm).aestronglyMeasurable (h01.mono fun y hy ↦ by
      change |G y * h y| ≤ G y
      rw [abs_of_nonneg (mul_nonneg (hG y) hy.1)]
      exact mul_le_of_le_one_right (hG y) hy.2)
  have hU : (∫ y, G y * h y ∂μ) ≤ ∫ y, G y ∂μ :=
    integral_mono_ae hQ hi (h01.mono fun y hy ↦ mul_le_of_le_one_right (hG y) hy.2)
  change 0 ≤ (∫ y, G y * h y ∂μ)/(∫ y, G y ∂μ) ∧
    (∫ y, G y * h y ∂μ)/(∫ y, G y ∂μ) ≤ 1
  exact ⟨div_nonneg hN hP.le, (div_le_one hP).mpr hU⟩

theorem gaussian_label_posterior_hasDerivAt {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]
    {h : HeatCoord q → ℝ} (hm : Measurable h) (h01 : ∀ᵐ y ∂μ, 0 ≤ h y ∧ h y ≤ 1)
    {R : ℝ} (hu : ∀ᵐ y ∂μ, heatNormSq y ≤ R)
    (z : HeatCoord q) (j : Fin q) :
    let k := gaussianHeatObservation s hs
    HasDerivAt (fun t ↦ observationPredictor k μ h (Function.update z j t))
      ((observationPredictor k μ (fun y ↦ h y * y j) z -
        observationPredictor k μ h z * observationPredictor k μ (fun y ↦ y j) z) /
        (2*(s:ℝ))) (z j) := by
  intro k
  have hi : Integrable h μ := (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (h01.mono fun y hy ↦ by
      change |h y| ≤ 1
      rw [abs_of_nonneg hy.1]
      exact hy.2)
  let G (y : HeatCoord q) := gaussianHeatDensity s (y,z)
  have mG : Measurable G :=
    (gaussianHeatDensity_measurable s q).comp (measurable_id.prodMk measurable_const)
  let C := (Real.sqrt (2 * Real.pi * (2 * (s : ℝ))))⁻¹ ^ q
  have iG : Integrable G μ := (integrable_const C).mono' mG.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ by
      change |G y| ≤ C
      rw [abs_of_nonneg (gaussianHeatDensity_nonneg s (y,z))]
      exact gaussianHeatDensity_uniform s y z)
  have bY : ∀ᵐ y ∂μ, |y j| ≤ Real.sqrt R := by
    filter_upwards [hu] with y hy
    have hsq : (y j)^2 ≤ R := (Finset.single_le_sum (fun i _ ↦ sq_nonneg (y i)) (Finset.mem_univ j)).trans hy
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
  have IY : Integrable (fun y ↦ G y * y j) μ := (iG.mul_const (Real.sqrt R)).mono'
    (mG.mul (measurable_pi_apply j)).aestronglyMeasurable (bY.mono fun y hy ↦ by
      change |G y * y j| ≤ G y * Real.sqrt R
      rw [abs_mul, abs_of_nonneg (gaussianHeatDensity_nonneg s (y,z))]
      exact mul_le_mul_of_nonneg_left hy (gaussianHeatDensity_nonneg s (y,z)))
  have IH : Integrable (fun y ↦ G y * h y) μ := (iG.mul_const 1).mono'
    (mG.mul hm).aestronglyMeasurable (h01.mono fun y hy ↦ by
      change |G y * h y| ≤ G y * 1
      rw [abs_mul, abs_of_nonneg (gaussianHeatDensity_nonneg s (y,z)), abs_of_nonneg hy.1]
      exact mul_le_mul_of_nonneg_left hy.2 (gaussianHeatDensity_nonneg s (y,z)))
  have IYH : Integrable (fun y ↦ G y * (h y * y j)) μ := IY.norm.mono'
    (mG.mul (hm.mul (measurable_pi_apply j))).aestronglyMeasurable (h01.mono fun y hy ↦ by
      rw [Real.norm_eq_abs]
      change |G y * (h y * y j)| ≤ |G y * y j|
      rw [show G y * (h y * y j) = (G y * y j) * h y by ring, abs_mul,abs_of_nonneg hy.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hy.2)
  let ρ := ∫ y, G y ∂μ
  let H := ∫ y, G y * h y ∂μ
  let Y := ∫ y, G y * y j ∂μ
  let YH := ∫ y, G y * (h y * y j) ∂μ
  have hP : 0 < ρ := gaussianMass_positive hs μ z
  have hS : (2*(s:ℝ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hs)
  have DH : (∫ y, (-(z j-y j)/(2*(s:ℝ)) * G y) * h y ∂μ) =
      (YH-z j*H)/(2*(s:ℝ)) := by
    have E (y : HeatCoord q) : (-(z j-y j)/(2*(s:ℝ))*G y)*h y =
        (G y*(h y*y j) - z j*(G y*h y))/(2*(s:ℝ)) := by ring
    simp_rw [E]
    rw [integral_div,integral_sub IYH (IH.const_mul _),integral_const_mul]
  have DR : (∫ y, -(z j-y j)/(2*(s:ℝ)) * G y ∂μ) =
      (Y-z j*ρ)/(2*(s:ℝ)) := by
    have E (y : HeatCoord q) : -(z j-y j)/(2*(s:ℝ)) * G y =
        (G y*y j - z j*G y)/(2*(s:ℝ)) := by ring
    simp_rw [E]
    rw [integral_div,integral_sub IY (iG.const_mul _),integral_const_mul]
  have D := (gaussian_weighted_flux_hasDerivAt hs μ hm hi z j).div
    (gaussian_convolution_hasDerivAt_target hs μ z j) (by rw [Function.update_eq_self]; exact hP.ne')
  rw [Function.update_eq_self] at D
  change HasDerivAt _ (((∫ y, (-(z j-y j)/(2*(s:ℝ))*G y)*h y ∂μ)*ρ -
    H*(∫ y, -(z j-y j)/(2*(s:ℝ))*G y ∂μ))/ρ^2) (z j) at D
  rw [DH,DR] at D
  change HasDerivAt _ ((YH/ρ - (H/ρ)*(Y/ρ))/(2*(s:ℝ))) (z j)
  convert D using 1
  field_simp [hS,hP.ne']
  ring

#print axioms gaussian_label_posterior_bounds
#print axioms gaussian_label_posterior_hasDerivAt
end
end WassersteinHarmonicMapUniqueness
