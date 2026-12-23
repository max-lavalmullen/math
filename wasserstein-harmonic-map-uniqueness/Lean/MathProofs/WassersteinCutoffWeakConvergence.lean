import MathProofs.WassersteinSmoothBoundaryTestApprox
import MathProofs.WassersteinBoundaryTestCutoff
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Smooth tests determine convergence of the cutoff harmonic measures on all bounded
    continuous tests. The compact cutoff is multiplied after approximation, so the
    approximating test functions never reach the pole. -/
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d

set_option maxHeartbeats 1300000 in
theorem cutoff_measure_weak_convergence_of_smooth_tests
    (μj : ℕ → Measure E) (μ : Measure E)
    [∀ j, IsProbabilityMeasure (μj j)] [IsProbabilityMeasure μ]
    {χ : E → ℝ} (χs : ContDiff ℝ ∞ χ) (χc : HasCompactSupport χ)
    (χb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    {p : E} (hp : p ∉ tsupport χ)
    (smoothTests : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → p ∉ tsupport g →
      Tendsto (fun j ↦ ∫ x, g x ∂μj j) atTop (𝓝 (∫ x, g x ∂μ)))
    (f : BoundedContinuousFunction E ℝ) :
    Tendsto (fun j ↦ ∫ x, f x ∂cutoffBoundaryMeasure (μj j) χ) atTop
      (𝓝 (∫ x, f x ∂cutoffBoundaryMeasure μ χ)) := by
  let F (x : E) := χ x*f x
  simp only [cutoffBoundaryMeasure_integral_eq χs.continuous.measurable (fun x => (χb x).1)]
  change Tendsto (fun j ↦ ∫ x, F x ∂μj j) atTop (𝓝 (∫ x, F x ∂μ))
  have bound := χc.isCompact.isBounded
  obtain ⟨r,sub⟩ := (Metric.isBounded_iff_subset_closedBall (0:E)).mp bound
  let R := max r 1
  have R0 : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have subR : tsupport χ ⊆ closedBall (0:E) R :=
    sub.trans (closedBall_subset_closedBall (le_max_left _ _))
  refine Metric.tendsto_nhds.mpr fun ε ε0 => ?_
  obtain ⟨g,gs,_,_,ge⟩ := continuous_smooth_approx_in_nested_balls f.continuous (0:E) R0
    (lt_add_of_pos_right R zero_lt_one) (show 0 < ε/4 by positivity)
  let G (x : E) := χ x*g x
  have GC : HasCompactSupport G := χc.mul_right
  have Gs : ContDiff ℝ ∞ G := χs.mul gs
  have ts : tsupport G ⊆ tsupport χ := closure_minimal (fun x hx => by
    by_contra hn
    exact hx (by simp [G,image_eq_zero_of_notMem_tsupport hn])) (isClosed_tsupport χ)
  have point (x : E) : ‖F x-G x‖ ≤ ε/4 := by
    by_cases hx : x ∈ tsupport χ
    · have HH := ge x (subR hx)
      change ‖χ x*f x-χ x*g x‖ ≤ _
      rw [← mul_sub,norm_mul,Real.norm_of_nonneg (χb x).1,Real.norm_eq_abs,abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left HH (χb x).1).trans
        (by have := mul_le_mul_of_nonneg_right (χb x).2 (show 0 ≤ ε/4 by positivity); simpa using this)
    · have hχ : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [F,G,hχ]
      positivity
  have eInt (ν : Measure E) [IsProbabilityMeasure ν] :
      dist (∫ x, F x ∂ν) (∫ x, G x ∂ν) ≤ ε/4 := by
    have FI : Integrable F ν := (χs.continuous.mul f.continuous).integrable_of_hasCompactSupport χc.mul_right
    have GI : Integrable G ν := Gs.continuous.integrable_of_hasCompactSupport GC
    rw [dist_eq_norm,← integral_sub FI GI]
    simpa using (norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ point))
  have t := smoothTests G Gs GC (fun h => hp (ts h))
  filter_upwards [Metric.tendsto_nhds.mp t (ε/4) (by positivity)] with j hj
  have A := eInt (μj j)
  have B := eInt μ
  have T := dist_triangle (∫ x, F x ∂μj j) (∫ x,G x ∂μj j) (∫ x, F x ∂μ)
  have S := dist_triangle (∫ x,G x ∂μj j) (∫ x,G x ∂μ) (∫ x,F x ∂μ)
  rw [dist_comm (∫ x,G x ∂μ) (∫ x,F x ∂μ)] at S
  linarith

#print axioms cutoff_measure_weak_convergence_of_smooth_tests
end
end WassersteinHarmonicMapUniqueness
