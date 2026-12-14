import MathProofs.WassersteinGaussianPosteriorLaw

/-! Exact weighted disintegration of the heat joint law through the
posterior, including when the unheated law is singular. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianPosterior_density_mul_integral {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]
    (z : HeatCoord q) (g : HeatCoord q → ℝ) :
    observationDensity (gaussianHeatObservation s hs) μ z *
      (∫ y,g y ∂gaussianPosteriorLaw hs μ z) =
      ∫ y, gaussianHeatDensity s (y,z)*g y ∂μ := by
  rw [gaussianPosteriorLaw_integral hs μ z g]
  exact density_mul_predictor _ μ (gaussianMass_positive hs μ) z

theorem gaussianPosterior_disintegration {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]
    (g : HeatCoord q × HeatCoord q → ℝ) (hg : Integrable g (gaussianObsJoint hs μ)) :
    (∫ p, g p ∂gaussianObsJoint hs μ) =
      ∫ z, observationDensity (gaussianHeatObservation s hs) μ z *
        (∫ y,g (y,z) ∂gaussianPosteriorLaw hs μ z) := by
  let k := gaussianHeatObservation (q := q) s hs
  change Integrable g (observationJoint k μ) at hg
  have I := (integrable_observationJoint_iff k μ g).mp hg
  change (∫ p,g p ∂observationJoint k μ) =
    ∫ z, observationDensity k μ z * (∫ y,g (y,z) ∂gaussianPosteriorLaw hs μ z)
  rw [integral_observationJoint,integral_prod_symm _ I]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ (gaussianPosterior_density_mul_integral hs μ z (fun y ↦ g (y,z))).symm

#print axioms gaussianPosterior_disintegration
end
end WassersteinHarmonicMapUniqueness
