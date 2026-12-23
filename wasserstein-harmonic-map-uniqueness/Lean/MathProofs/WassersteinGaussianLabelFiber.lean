import MathProofs.WassersteinGaussianPosteriorLaw
import MathProofs.WassersteinLabelCovariance

/-! Heat conditioning a bounded label gives a covariance no larger
than one quarter of the conditional kinetic defect. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianPosterior_label_covariance_le {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ] (z : HeatCoord q)
    {h v : HeatCoord q → ℝ} (mh : Measurable h) (hb : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (mv : Measurable v) (hv : MemLp v 2 μ) :
    (∫ y, (h y-observationPredictor (gaussianHeatObservation s hs) μ h z)*
      (v y-observationPredictor (gaussianHeatObservation s hs) μ v z) ∂gaussianPosteriorLaw hs μ z)^2 ≤
    (1/4:ℝ)*(∫ y, (v y-observationPredictor (gaussianHeatObservation s hs) μ v z)^2
      ∂gaussianPosteriorLaw hs μ z) := by
  let π := gaussianPosteriorLaw hs μ z
  letI : IsProbabilityMeasure π := gaussianPosteriorLaw_probability hs μ z
  have S : Integrable (fun y ↦ (v y)^2) μ :=
    (memLp_two_iff_integrable_sq mv.aestronglyMeasurable).mp hv
  have VP : MemLp v 2 π := (memLp_two_iff_integrable_sq mv.aestronglyMeasurable).mpr
    (gaussianPosteriorLaw_integrable hs μ z (mv.pow_const 2) S)
  simpa only [π,gaussianPosteriorLaw_integral hs μ z h] using
    probability_unit_label_covariance_le (μ:=π) mh.aestronglyMeasurable
      (Eventually.of_forall hb) VP (observationPredictor (gaussianHeatObservation s hs) μ v z)

#print axioms gaussianPosterior_label_covariance_le
end
end WassersteinHarmonicMapUniqueness
