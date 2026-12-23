import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Both nested integrals in the entropy Poisson cross term pass to
the limit with a common entropy bound. No trace regularity of the
unregularized entropy is needed for this scalar passage. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem bounded_poisson_cross_tendsto {l : Filter I} [l.IsCountablyGenerated]
    (κ : Kernel X Y) [IsMarkovKernel κ] (μ : Measure X)
    {ψ : X → ℝ} (iψ : Integrable ψ μ)
    {f : I → X → ℝ} {b : I → Y → ℝ} {F : X → ℝ} {B : Y → ℝ}
    (mf : ∀ i, Measurable (f i)) (mb : ∀ i, Measurable (b i))
    {M : ℝ} (bf : ∀ i x, ‖f i x‖ ≤ M) (bb : ∀ i y, ‖b i y‖ ≤ M)
    (lf : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (F x)))
    (lb : ∀ x, ∀ᵐ y ∂κ x, Tendsto (fun i ↦ b i y) l (𝓝 (B y))) :
    Tendsto (fun i ↦ ∫ x, ψ x*(f i x-(∫ y, b i y ∂κ x)) ∂μ) l
      (𝓝 (∫ x, ψ x*(F x-(∫ y, B y ∂κ x)) ∂μ)) := by
  have inside (x : X) : Tendsto (fun i ↦ ∫ y, b i y ∂κ x) l (𝓝 (∫ y, B y ∂κ x)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ : Y ↦ M)
      (Eventually.of_forall fun i ↦ (mb i).aestronglyMeasurable)
      (Eventually.of_forall fun i ↦ ae_of_all _ (bb i)) (integrable_const _) (lb x)
  have ib (i : I) (x : X) : ‖∫ y, b i y ∂κ x‖ ≤ M := by
    simpa only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using
      (norm_integral_le_of_norm_le_const (μ:=κ x) (ae_of_all _ (bb i)))
  apply tendsto_integral_filter_of_dominated_convergence (fun x : X ↦ (2*M)*‖ψ x‖)
  · exact Eventually.of_forall (fun i ↦
      iψ.aestronglyMeasurable.mul (((mf i).sub
        ((mb i).stronglyMeasurable.integral_kernel (κ:=κ)).measurable).aestronglyMeasurable))
  · exact Eventually.of_forall (fun i ↦ ae_of_all _ (fun x ↦ by
      rw [norm_mul,mul_comm (2*M)]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [bf i x,ib i x]))
        (norm_nonneg _)))
  · exact iψ.norm.const_mul _
  · exact lf.mono fun x hx ↦ tendsto_const_nhds.mul (hx.sub (inside x))

#print axioms bounded_poisson_cross_tendsto
end
end WassersteinHarmonicMapUniqueness
