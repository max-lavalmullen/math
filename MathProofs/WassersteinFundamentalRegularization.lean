import MathProofs.WassersteinFundamentalDiracDistribution
import MathProofs.WassersteinCompactConvolutionLaplacian
import MathProofs.WassersteinSmoothHarmonicMean

/-! Smooth radial regularization of a fundamental pole with an exact
compact Laplacian, and exact agreement with the unregularized
potential off the smoothing ball. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff Convolution InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "K" => (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)

def regularizedFundamentalPotential (p : E) (r : ℝ) (x : E) : ℝ :=
  normalizedRadialAverage (sourceFundamentalPotential 0) r (x-p)

theorem regularizedFundamentalPotential_smooth (hd : 2 ≤ d) (p : E) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ∞ (regularizedFundamentalPotential p r) :=
  (normalizedRadialAverage_smooth (sourceFundamentalPotential_locallyIntegrable_at_zero hd) hr).comp
    (contDiff_id.sub contDiff_const)

set_option maxHeartbeats 750000 in
theorem regularizedFundamentalPotential_laplacian (hd : 2 ≤ d) (p : E) {r : ℝ} (hr : 0 < r) (x : E) :
    Δ (regularizedFundamentalPotential p r) x = -fundamentalFluxConstant d * normalizedRadialDensity p r x := by
  change Δ (fun y ↦ normalizedRadialAverage (sourceFundamentalPotential 0) r (y-p)) x = _
  rw [laplacian_translated_test,normalizedRadialAverage_eq_convolution,
    compact_convolution_laplacian (sourceFundamentalPotential_locallyIntegrable_at_zero hd)
      (normalizedInteriorKernel_smooth r) (normalizedInteriorKernel_compact hr)]
  let f (y : E) := normalizedInteriorKernel r (x-p-y)
  have fs : ContDiff ℝ ∞ f := (normalizedInteriorKernel_smooth r).comp (contDiff_const.sub contDiff_id)
  have fc : HasCompactSupport f :=
    (normalizedInteriorKernel_compact hr).comp_homeomorph (Homeomorph.subLeft (x-p))
  have eq (y : E) : Δ f y = Δ (normalizedInteriorKernel r) (x-p-y) :=
    laplacian_reflected_test (contDiff_infty.mp (normalizedInteriorKernel_smooth r) 2) (x-p) y
  simp_rw [← eq]
  rw [sourceFundamentalPotential_dirac_distribution_at_zero hd fs fc]
  simp only [f,normalizedInteriorKernel,normalizedRadialDensity,sub_zero,neg_mul]

theorem regularizedFundamentalPotential_eq_off_closedBall (p : E) {r : ℝ} (hr : 0 < r)
    {x : E} (hx : r < dist x p) :
    regularizedFundamentalPotential p r x = sourceFundamentalPotential p x := by
  let D : Set E := ({(0:E)} : Set E)ᶜ
  have ppos : 0 < ‖x-p‖ := hr.trans (by simpa only [dist_eq_norm] using hx)
  have xo : x-p ∈ D := norm_pos_iff.mp ppos
  have sm : ContDiffOn ℝ ∞ (sourceFundamentalPotential (0:E)) D :=
    fun y hy ↦ (sourceFundamentalPotential_contDiffAt (show y ≠ 0 from hy)).contDiffWithinAt
  have ha : HarmonicOnNhd (sourceFundamentalPotential (0:E)) D :=
    fun y hy ↦ sourceFundamentalPotential_harmonicAt (show y ≠ 0 from hy)
  have H := smooth_harmonic_hasInteriorRadialMean isClosed_singleton.isOpen_compl sm ha
  let R := (r+‖x-p‖)/2
  have hR : r < R := by dsimp [R]; linarith [show r < ‖x-p‖ from hx]
  have P : closedBall (x-p) R ⊆ D := by
    intro y hy
    intro y0
    have eq : y = 0 := y0
    subst y
    have hl : ‖x-p‖ ≤ R := by simpa only [mem_closedBall,dist_zero_left] using hy
    dsimp [R] at hl
    linarith [show r < ‖x-p‖ from hx]
  have Hm := H (x-p) xo r R hr hR P
  change normalizedRadialAverage (sourceFundamentalPotential 0) r (x-p) =
    sourceFundamentalPotential p x
  exact Hm.symm.trans (by simp [sourceFundamentalPotential])

#print axioms regularizedFundamentalPotential_laplacian
#print axioms regularizedFundamentalPotential_eq_off_closedBall
end
end WassersteinHarmonicMapUniqueness
