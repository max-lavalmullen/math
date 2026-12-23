import MathProofs.WassersteinUnitBallIsotropy
import MathProofs.WassersteinDirectionalPairing
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/-! Exact change of variables from the truncated two-point Lebesgue
integral in LMTV (2.1) to the moving-domain unit-ball integral. -/
open MeasureTheory Set
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d

theorem ball_shift_scale (Ω : Set E) (hΩ : MeasurableSet Ω) (x : E)
    {t : ℝ} (ht : 0 < t) (a : E → ℝ) :
    (∫ y in Ω ∩ Metric.closedBall x t, a y) =
      t^d * ∫ z in sourceBall d, Ω.indicator (fun _ ↦ a (x+t•z)) (x+t•z) := by
  classical
  have hS : MeasurableSet (Ω ∩ Metric.closedBall x t) :=
    hΩ.inter Metric.isClosed_closedBall.measurableSet
  let H := (Ω ∩ Metric.closedBall x t).indicator a
  let K := fun y : E ↦ H (x+y)
  have hpre (z : E) : x+t•z ∈ Metric.closedBall x t ↔ z ∈ sourceBall d := by
    simp only [Metric.mem_closedBall, sourceBall, dist_eq_norm, add_sub_cancel_left, sub_zero,
      norm_smul, Real.norm_of_nonneg ht.le]
    exact (mul_le_iff_le_one_right ht)
  have he : (fun z : E ↦ K (t•z)) =
      (sourceBall d).indicator (fun z ↦ Ω.indicator (fun _ ↦ a (x+t•z)) (x+t•z)) := by
    funext z
    have hp := hpre z
    by_cases b : z ∈ sourceBall d <;> by_cases c : x+t•z ∈ Ω <;>
      simp [K,H,b,c,hp]
  have hc : (∫ z : E, K (t•z)) = (t^d)⁻¹ * ∫ y : E, K y := by
    simpa [finrank_euclideanSpace_fin, smul_eq_mul] using
      Measure.integral_comp_smul_of_nonneg volume K t (hR := ht.le)
  have hh : (∫ y : E, K y) = ∫ y in Ω ∩ Metric.closedBall x t, a y := by
    rw [show (∫ y : E, K y) = ∫ y : E, H y from integral_add_left_eq_self H x]
    exact integral_indicator hS
  have hn : t^d ≠ 0 := pow_ne_zero _ ht.ne'
  have hB : MeasurableSet (sourceBall d) := Metric.isClosed_closedBall.measurableSet
  rw [he, integral_indicator hB, hh] at hc
  change _ = t^d * (∫ z in sourceBall d, Ω.indicator (fun _ ↦ a (x+t•z)) (x+t•z))
  rw [hc]
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]

def lmtvDirApprox (Ω : Set E) (t : ℝ) (cost : E → E → ℝ) : ℝ :=
  (∫ x in Ω, ∫ y in Ω ∩ Metric.closedBall x t, cost x y) / (2 * lmtvCd d * t^(d+2))

def lmtvDirDirectional (Ω : Set E) (t : ℝ) (cost : E → E → ℝ) : ℝ :=
  (∫ x in Ω, ∫ z in sourceBall d,
      Ω.indicator (fun _ ↦ cost x (x+t•z)) (x+t•z)) / (2 * lmtvCd d * t^2)

theorem lmtv_metric_rescale {Ω : Set E} (hΩ : MeasurableSet Ω)
    (cost : E → E → ℝ) {t : ℝ} (ht : 0 < t) :
    lmtvDirApprox Ω t cost = lmtvDirDirectional Ω t cost := by
  unfold lmtvDirApprox lmtvDirDirectional
  simp_rw [ball_shift_scale Ω hΩ _ ht]
  rw [integral_const_mul, pow_add]
  by_cases hc : lmtvCd d = 0
  · simp [hc]
  · field_simp [hc, ht.ne', pow_ne_zero] <;> ring

#print axioms ball_shift_scale
#print axioms lmtv_metric_rescale
end
end WassersteinHarmonicMapUniqueness
