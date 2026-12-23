import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Uniformly small values on a finite-measure slice imply strong L²
convergence to zero. -/
open Set Filter MeasureTheory Metric
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {Z I : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
  {l : Filter I}

theorem strong_zero_of_uniform_small_L2 (F : I → Lp ℝ 2 μ)
    (small : ∀ ε > (0:ℝ), ∀ᶠ t in l, ∀ᵐ x ∂μ, ‖F t x‖ ≤ ε) :
    Tendsto F l (𝓝 0) := by
  let C : Lp ℝ 2 μ := (memLp_const (p := 2) (μ := μ) (1:ℝ)).toLp (fun _ => 1)
  have ce : ⇑C =ᵐ[μ] (fun _ => (1:ℝ)) := (memLp_const (1:ℝ)).coeFn_toLp
  apply Metric.tendsto_nhds.mpr
  intro ε ε0
  let δ := ε/(‖C‖+1)
  have δ0 : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [small δ δ0] with t ht
  rw [dist_zero_right]
  have b : ‖F t‖ ≤ δ * ‖C‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ht,ce] with x hx h
    simpa only [h,norm_one,mul_one] using hx
  have e : δ*(‖C‖+1) = ε := by dsimp [δ]; field_simp
  exact b.trans_lt (by nlinarith only [e, δ0])

#print axioms strong_zero_of_uniform_small_L2
end
end WassersteinHarmonicMapUniqueness
