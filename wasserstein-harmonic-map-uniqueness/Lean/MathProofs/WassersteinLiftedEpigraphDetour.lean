import MathProofs.WassersteinStraightSegment
import MathProofs.WassersteinGraphFold

/-! A common vertical lift turns a possibly exterior chord into three
interior chords of length O(t). This avoids weak derivatives of distance
observables in the collar argument. -/
open Set Metric
open scoped NNReal
namespace WassersteinHarmonicMapUniqueness
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem epigraph_upward_chord {g : X → ℝ} {x : X×ℝ} (hx : x ∈ graphEpigraph g)
    {r : ℝ} (hr : 0 ≤ r) :
    straightInterior (graphEpigraph g) x (0,r) := by
  intro u hu
  change g (x.1+u • (0:X)) < x.2+u*r
  rw [smul_zero,add_zero]
  exact hx.trans_le (le_add_of_nonneg_right (mul_nonneg hu.1 hr))

theorem epigraph_lifted_chord {g : X → ℝ} {L : ℝ≥0} (lg : LipschitzWith L g)
    {x w : X×ℝ} (hx : x ∈ graphEpigraph g) {r : ℝ} (r0 : 0 ≤ r)
    (h₁ : ‖w.1‖ ≤ r) (h₂ : |w.2| ≤ r) :
    straightInterior (graphEpigraph g) (x+(0,((L:ℝ)+1)*r)) w := by
  intro u hu
  change g (x.1+0+u • w.1) < x.2+((L:ℝ)+1)*r+u*w.2
  rw [add_zero]
  have distx : dist (x.1+u • w.1) x.1 = u*‖w.1‖ := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hu.1]
  have gdiff := lg.dist_le_mul (x.1+u • w.1) x.1
  rw [Real.dist_eq,distx] at gdiff
  have gd : g (x.1+u • w.1) - g x.1 ≤ (L:ℝ)*r :=
    (le_abs_self _).trans (gdiff.trans (mul_le_mul_of_nonneg_left
      ((by simpa only [one_mul] using mul_le_mul_of_nonneg_right hu.2 (norm_nonneg w.1) :
        u*‖w.1‖ ≤ ‖w.1‖).trans h₁) L.coe_nonneg))
  have v : -r ≤ u*w.2 := by
    have v0 : -r ≤ w.2 := (abs_le.mp h₂).1
    have v1 := mul_le_mul_of_nonneg_left v0 hu.1
    have v2 : u*r ≤ r := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hu.2 r0
    linarith
  have hstrict : g x.1 < x.2 := hx
  nlinarith [gd,v]

theorem square_metric_three_chord_bound {M : Type*} [MetricSpace M] (a b c d : M) :
    dist a d^2 ≤ 3*(dist a b^2+dist b c^2+dist c d^2) := by
  have tri : dist a d ≤ dist a b+dist b c+dist c d := by
    linarith [dist_triangle a c d,dist_triangle a b c]
  refine ((sq_le_sq₀ dist_nonneg (by positivity)).mpr tri).trans ?_
  nlinarith [sq_nonneg (dist a b-dist b c),sq_nonneg (dist b c-dist c d),
    sq_nonneg (dist a b-dist c d)]

#print axioms epigraph_upward_chord
#print axioms epigraph_lifted_chord
#print axioms square_metric_three_chord_bound
end WassersteinHarmonicMapUniqueness
