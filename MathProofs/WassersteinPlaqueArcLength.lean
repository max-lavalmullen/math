import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Exact conversion of a positive-length arc integral to the probability
time parameter. The endpoints of the restriction carry no Lebesgue mass. -/
open MeasureTheory MeasureTheory.Measure Set
namespace WassersteinHarmonicMapUniqueness

theorem plaque_arclength_to_unit_action (A : ℝ → ℝ) (a : ℝ) {r : ℝ}
    (hr : 0 < r) :
    (∫ u in Ioc a (a+r), A u ∂volume) =
      r*(∫ t in Icc 0 1, A (a+t*r) ∂volume) := by
  have eq : (∫ t in Icc (0:ℝ) 1, A (a+t*r) ∂volume) =
      ∫ t in Ioc (0:ℝ) 1, A (a+t*r) ∂volume := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [eq,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hr.le)]
  have B := intervalIntegral.smul_integral_comp_mul_right (a:=0) (b:=1)
    (fun t ↦ A (a+t)) r
  rw [zero_mul,one_mul,intervalIntegral.integral_comp_add_left,add_zero] at B
  exact B.symm

#print axioms plaque_arclength_to_unit_action
end WassersteinHarmonicMapUniqueness
