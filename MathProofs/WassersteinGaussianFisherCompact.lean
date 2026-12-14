import MathProofs.WassersteinGaussianFisher

/-! The original scalar sum of squared log-density derivatives for the
paper's compact target, not an abstract score field. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators MeasureTheory
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem compact_support_coordinate_memLp {q : ℕ} (μ : Measure (HeatCoord q)) [IsFiniteMeasure μ]
    {D : Set (HeatCoord q)} (hD : IsCompact D) (hμ : μ Dᶜ = 0) (j : Fin q) :
    MemLp (fun y : HeatCoord q ↦ y j) 2 μ := by
  obtain ⟨C,hC⟩ := hD.bddAbove_image (continuous_abs.comp (continuous_apply j)).continuousOn
  apply MemLp.of_bound (measurable_pi_apply j).aestronglyMeasurable C
  have ha : ∀ᵐ y ∂μ, y ∈ D := by
    rwa [ae_iff]
  filter_upwards [ha] with y hy
  rw [Real.norm_eq_abs]
  exact hC (mem_image_of_mem _ hy)

theorem gaussian_fisher_compact {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]
    {D : Set (HeatCoord q)} (hD : IsCompact D) (hμ : μ Dᶜ = 0) :
    (∑ j : Fin q, ∫ z, observationDensity (gaussianHeatObservation s hs) μ z *
      (deriv (fun t ↦ Real.log (observationDensity (gaussianHeatObservation s hs) μ
        (Function.update z j t))) (z j))^2) ≤ (q : ℝ) / (2 * (s : ℝ)) := by
  have H (j : Fin q) := compact_support_coordinate_memLp μ hD hμ j
  simp_rw [gaussianObservedScore_deriv hs μ _ _ ((H _).integrable (by norm_num))]
  exact gaussian_fisher_sum hs μ H

#print axioms gaussian_fisher_compact
end
end WassersteinHarmonicMapUniqueness
