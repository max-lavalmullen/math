import MathProofs.WassersteinReverseHolderContinuousTests

/-! Weak limits preserve the dual L² bound if square tests converge
for the control measures. In the intended graph approximation, one
can use projected measure rather than assert convergence of surface
Jacobian densities. This file does not construct the approximants. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {Y : Type*} [MeasurableSpace Y] [MetricSpace Y] [BorelSpace Y]

theorem finiteMeasure_L2_density_of_weak_test_limits {I : Type*} {l : Filter I} [l.NeBot]
    {μ σ : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure σ] [(μ+σ).WeaklyRegular]
    {A : ℝ} (A0 : 0 ≤ A) (μi σi : I → Measure Y)
    (hμi : ∀ f : BoundedContinuousFunction Y ℝ, Tendsto (fun i ↦ ∫ x, f x ∂μi i) l (𝓝 (∫ x, f x ∂μ)))
    (hσi : ∀ f : BoundedContinuousFunction Y ℝ, Tendsto (fun i ↦ ∫ x, f x^2 ∂σi i) l (𝓝 (∫ x, f x^2 ∂σ)))
    (bound : ∀ f : BoundedContinuousFunction Y ℝ, ∀ᶠ i in l,
      (∫ x, f x ∂μi i) ≤ A*Real.sqrt (∫ x, f x^2 ∂σi i)) :
    μ ≪ σ ∧ ∃ hk : MemLp (fun x ↦ (μ.rnDeriv σ x).toReal) 2 σ,
      (∫ x, ((μ.rnDeriv σ x).toReal)^2 ∂σ) ≤ A^2 := by
  apply finiteMeasure_L2_density_of_continuous_tests A0
  intro f
  exact le_of_tendsto_of_tendsto (hμi f)
    (tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp (hσi f))) (bound f)

#print axioms finiteMeasure_L2_density_of_weak_test_limits
end
end WassersteinHarmonicMapUniqueness
