import MathProofs.WassersteinGaussianFisherCompact

/-! The actual Bayes posterior is a normalized probability measure.
Its mean is the observed flux quotient even for singular latent laws. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
variable (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]

def gaussianPosteriorLaw (z : HeatCoord q) : Measure (HeatCoord q) :=
  μ.withDensity (fun y ↦ ENNReal.ofReal
    (gaussianHeatDensity s (y,z)/observationDensity (gaussianHeatObservation s hs) μ z))

theorem gaussianPosterior_weight_measurable (z : HeatCoord q) :
    Measurable (fun y ↦ gaussianHeatDensity s (y,z)/
      observationDensity (gaussianHeatObservation s hs) μ z) :=
  ((gaussianHeatDensity_measurable s q).comp (measurable_id.prodMk measurable_const)).div_const _

theorem gaussianPosterior_weight_nonneg (z y : HeatCoord q) :
    0 ≤ gaussianHeatDensity s (y,z)/observationDensity (gaussianHeatObservation s hs) μ z :=
  div_nonneg (gaussianHeatDensity_nonneg s (y,z)) (gaussianMass_positive hs μ z).le

theorem gaussianPosterior_weight_bounded (z : HeatCoord q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y,
      gaussianHeatDensity s (y,z) / observationDensity (gaussianHeatObservation s hs) μ z ≤ C := by
  let C := (Real.sqrt (2 * Real.pi * (2 * (s : ℝ))))⁻¹ ^ q
  let r := observationDensity (gaussianHeatObservation s hs) μ z
  have r0 : 0 < r := gaussianMass_positive hs μ z
  have c0 : 0 ≤ C := by dsimp [C]; positivity
  exact ⟨C/r,div_nonneg c0 r0.le,fun y ↦ div_le_div_of_nonneg_right
    (gaussianHeatDensity_uniform s y z) r0.le⟩

theorem gaussianPosterior_weight_integrable (z : HeatCoord q) :
    Integrable (fun y ↦ gaussianHeatDensity s (y,z)/
      observationDensity (gaussianHeatObservation s hs) μ z) μ := by
  obtain ⟨C,C0,H⟩ := gaussianPosterior_weight_bounded hs μ z
  refine (integrable_const C).mono' (gaussianPosterior_weight_measurable hs μ z).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (gaussianPosterior_weight_nonneg hs μ z y)]
  exact H y

instance gaussianPosteriorLaw_probability (z : HeatCoord q) :
    IsProbabilityMeasure (gaussianPosteriorLaw hs μ z) := by
  constructor
  unfold gaussianPosteriorLaw
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (gaussianPosterior_weight_integrable hs μ z)
      (Eventually.of_forall (gaussianPosterior_weight_nonneg hs μ z)),integral_div]
  let ρ := observationDensity (gaussianHeatObservation s hs) μ z
  change ENNReal.ofReal (ρ/ρ) = 1
  rw [div_self (gaussianMass_positive hs μ z).ne',ENNReal.ofReal_one]

theorem gaussianPosteriorLaw_integral (z : HeatCoord q) (f : HeatCoord q → ℝ) :
    (∫ y, f y ∂gaussianPosteriorLaw hs μ z) =
       observationPredictor (gaussianHeatObservation s hs) μ f z := by
  unfold gaussianPosteriorLaw
  rw [integral_withDensity_eq_integral_toReal_smul
    (gaussianPosterior_weight_measurable hs μ z).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (gaussianPosterior_weight_nonneg hs μ z _),smul_eq_mul]
  unfold observationPredictor observationFlux
  rw [← integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun y ↦ by
    change (gaussianHeatDensity s (y,z) / observationDensity (gaussianHeatObservation s hs) μ z)*f y =
      (gaussianHeatDensity s (y,z) * f y) / observationDensity (gaussianHeatObservation s hs) μ z
    ring

theorem gaussianPosteriorLaw_integrable (z : HeatCoord q) {f : HeatCoord q → ℝ}
    (mf : Measurable f) (hf : Integrable f μ) :
    Integrable f (gaussianPosteriorLaw hs μ z) := by
  obtain ⟨C,C0,H⟩ := gaussianPosterior_weight_bounded hs μ z
  apply (integrable_withDensity_iff_integrable_smul'
    (gaussianPosterior_weight_measurable hs μ z).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr
  apply (hf.norm.const_mul C).mono'
  · exact ((gaussianPosterior_weight_measurable hs μ z).ennreal_ofReal.ennreal_toReal.mul mf).aestronglyMeasurable
  · exact Eventually.of_forall fun y ↦ by
      simp only [smul_eq_mul,ENNReal.toReal_ofReal (gaussianPosterior_weight_nonneg hs μ z _),
        norm_mul,Real.norm_eq_abs,abs_of_nonneg (gaussianPosterior_weight_nonneg hs μ z _)]
      exact mul_le_mul_of_nonneg_right (H y) (abs_nonneg _)

#print axioms gaussianPosteriorLaw_probability
#print axioms gaussianPosteriorLaw_integral
#print axioms gaussianPosteriorLaw_integrable
end
end WassersteinHarmonicMapUniqueness
