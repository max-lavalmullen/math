import MathProofs.WassersteinTraceLabel
import MathProofs.WassersteinPowerEntropySemicont

/-! The manuscript's purely measure-theoretic final implication from
the boundary-sequence conditions. The required source-domain PDE facts
and boundary-sequence existence remain separate. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem entropy_comparison_boundary_final_step {q : ℕ} {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (μ : ProbabilityMeasure (Coord q)) (a b : ℕ → ProbabilityMeasure (Coord q))
    {C : Set (Coord q)} (hc : IsCompact C) (hμ : (μ : Measure (Coord q)) Cᶜ = 0)
    (ha : ∀ n, (a n : Measure (Coord q)) Cᶜ = 0)
    (hb : ∀ n, (b n : Measure (Coord q)) Cᶜ = 0)
    (hac : (μ : Measure (Coord q)) ≪ volume)
    (hwa : Tendsto a atTop (𝓝 μ)) (hwb : Tendsto b atTop (𝓝 μ))
    (u : ℕ → ℝ)
    (hU : Tendsto u atTop (𝓝 (powerEntropy β (μ : Measure (Coord q)))))
    (hua : ∀ᶠ n in atTop, powerEntropy β (a n : Measure (Coord q)) ≤ u n)
    (hub : ∀ᶠ n in atTop, powerEntropy β (b n : Measure (Coord q)) ≤ u n)
    (c : ℝ) (hconst : ∀ n, (∫ x, mixtureLabel (a n : Measure (Coord q))
      (b n : Measure (Coord q)) x ^ 2 ∂equalMixture (a n : Measure (Coord q))
        (b n : Measure (Coord q))) = c) :
    c = 1/4 ∧ ∀ n, a n = b n := by
  have hA := euclidean_powerEntropy_tendsto_of_upper hβ hβ' μ a hc hμ ha hac hwa u hU hua
  have hB := euclidean_powerEntropy_tendsto_of_upper hβ hβ' μ b hc hμ hb hac hwb u hU hub
  exact boundary_trace_forces_equal_constant_moment hβ hβ' μ a b hc hμ ha hb hac hwa hwb
    hA hB c hconst

#print axioms entropy_comparison_boundary_final_step
end
end WassersteinHarmonicMapUniqueness
