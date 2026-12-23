import MathProofs.WassersteinUniformZeroSlice
import MathProofs.WassersteinZeroBoundaryApproximation

open Set Filter Metric MeasureTheory
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
open MathProofs.WassersteinZeroBoundaryApproximation
noncomputable section
variable {Z Y : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ]
  [MetricSpace Y]

theorem strong_zero_slice_from_compact_zero_collar {Ω : Set Y} {u : Y → ℝ}
    (hc : IsCompact (frontier Ω))
    (trace : ∀ y ∈ frontier Ω, Tendsto u (𝓝[Ω] y) (𝓝 0))
    (y : Z → ℝ → Y) (b : Z → Y) {C : ℝ}
    (hC : 0 ≤ C) (F : ℝ → Lp ℝ 2 ρ)
    (geom : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ x ∂ρ, y x t ∈ Ω ∧
      b x ∈ frontier Ω ∧ dist (y x t) (b x) ≤ C*t ∧ F t x = u (y x t)) :
    Tendsto F (𝓝[>] 0) (𝓝 0) := by
  apply strong_zero_of_uniform_small_L2
  intro ε ε0
  obtain ⟨r,hr,U,_,hU,hsmall⟩ := uniform_open_collar_of_zero_trace hc trace ε0
  have ht : ∀ᶠ t : ℝ in 𝓝 0, C*t < r :=
    (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const (by simpa using hr)
  filter_upwards [geom,ht.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with t h H
  filter_upwards [h] with x hx
  have hy : y x t ∈ U := hU (closedBall_subset_cthickening hx.2.1 r (hx.2.2.1.trans H.le))
  rw [hx.2.2.2]
  exact (hsmall (y x t) ⟨hy,hx.1⟩).le

#print axioms strong_zero_slice_from_compact_zero_collar
end
end WassersteinHarmonicMapUniqueness
