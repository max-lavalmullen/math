import MathProofs.WassersteinGaussianConditionalPairing
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! A bounded continuous predictor evaluated at the heat-perturbed
observation converges in mean square as heat amplitude tends to zero. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianContinuousPredictor_mse_tendsto_zero {q : ℕ} (μ : Measure (HeatCoord q))
    [IsProbabilityMeasure μ] (g : HeatCoord q →ᵇ ℝ) :
    Tendsto (fun b : ℝ ↦ ∫ p : HeatCoord q × HeatCoord q, (g p.1-g (p.1+b • p.2))^2
      ∂(μ.prod (heatNoise q 1))) (𝓝 0) (𝓝 0) := by
  let X := HeatCoord q
  letI : IsProbabilityMeasure (heatNoise q 1) := heatNoise_probability q (by norm_num)
  let J := μ.prod (heatNoise q 1)
  let A (b : ℝ) (p : X × X) := (g p.1-g (p.1+b • p.2))^2
  have mb (b : ℝ) : Measurable (A b) :=
    ((g.continuous.measurable.comp measurable_fst).sub
      (g.continuous.measurable.comp (measurable_fst.add (measurable_const.smul measurable_snd)))).pow_const 2
  have R (b : ℝ) (p : X × X) : ‖A b p‖ ≤ (2*‖g‖)^2 := by
    change |(g p.1-g (p.1+b • p.2))^2| ≤ _
    rw [abs_pow]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    apply (abs_sub _ _).trans
    rw [two_mul]
    exact add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)
  have T (p : X × X) : Tendsto (fun b ↦ A b p) (𝓝 (0:ℝ)) (𝓝 (0:ℝ)) := by
    have H : Continuous (fun b : ℝ ↦ A b p) :=
      (continuous_const.sub (g.continuous.comp (continuous_const.add
        (continuous_id.smul continuous_const)))).pow 2
    have E : A 0 p = 0 := by simp [A]
    have T : Tendsto (fun b ↦ A b p) (𝓝 0) (𝓝 (A 0 p)) := H.continuousAt
    rwa [E] at T
  have HH := tendsto_integral_filter_of_dominated_convergence (μ:=J)
    (F:=A) (f:=fun _ ↦ (0:ℝ)) (bound:=fun _ ↦ (2*‖g‖)^2)
    (Eventually.of_forall fun b ↦ (mb b).aestronglyMeasurable)
    (Eventually.of_forall fun b ↦ Eventually.of_forall (R b))
    (integrable_const _) (Eventually.of_forall T)
  simpa only [integral_zero] using HH

#print axioms gaussianContinuousPredictor_mse_tendsto_zero
end
end WassersteinHarmonicMapUniqueness
