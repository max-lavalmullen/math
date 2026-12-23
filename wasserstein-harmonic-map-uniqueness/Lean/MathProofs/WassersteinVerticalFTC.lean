import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Quantitative one-dimensional estimates along inward vertical lines. -/
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem vertical_interval_sq_integral_of_integrable {v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (ia : IntervalIntegrable v volume a b) (isq : IntervalIntegrable (fun t ↦ (v t)^2) volume a b) :
    (∫ t in a..b, v t)^2 ≤ (b-a) * ∫ t in a..b, (v t)^2 := by
  rcases eq_or_lt_of_le hab with rfl|h
  · simp
  let A := ∫ t in a..b, v t
  let B := b-a
  have hB : 0 < B := sub_pos.mpr h
  let c := A/B
  have ib := ia.const_mul (2*c)
  have ic : IntervalIntegrable (fun _ : ℝ ↦ c^2) volume a b := continuous_const.intervalIntegrable a b
  have e : (∫ t in a..b, (v t-c)^2) =
      (∫ t in a..b, (v t)^2) - 2*c*A + B*c^2 := by
    calc
      (∫ t in a..b, (v t-c)^2) = ∫ t in a..b, ((v t)^2-(2*c)*v t)+(c^2) := by
        apply intervalIntegral.integral_congr
        intro t _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (isq.sub ib) ic,
          intervalIntegral.integral_sub isq ib, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const]
        simp [A,B,smul_eq_mul]
  have n := intervalIntegral.integral_nonneg (μ := volume) hab (fun t _ ↦ sq_nonneg (v t-c))
  rw [e] at n
  have m : B*c = A := by dsimp [B,c]; field_simp
  have nn := mul_nonneg hB.le n
  change A^2 ≤ B * _
  calc
    A^2 = B*(2*c*A) - B*(B*c^2) := by rw [← m]; ring
    _ ≤ B * ∫ t in a..b, (v t)^2 := by linarith only [nn]

theorem vertical_interval_sq_integral {v : ℝ → ℝ} (hv : Continuous v) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, v t)^2 ≤ (b-a) * ∫ t in a..b, (v t)^2 :=
  vertical_interval_sq_integral_of_integrable hab (hv.intervalIntegrable _ _)
    ((hv.pow 2).intervalIntegrable _ _)

theorem vertical_endpoint_l2 {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) {a b : ℝ} (hab : a ≤ b) :
    (u b-u a)^2 ≤ (b-a) * ∫ t in a..b, (deriv u t)^2 := by
  have hc := hu.continuous_deriv le_rfl
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦
    ((hu.differentiable (by norm_num)) x).hasDerivAt) (hc.intervalIntegrable a b)
  rw [← H]
  exact vertical_interval_sq_integral hc hab

theorem vertical_value_sq_le {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) {s T : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ T) :
    (u 0)^2 ≤ 2*(u s)^2 + 2*s*∫ t in 0..T, (deriv u t)^2 := by
  have hd := hu.continuous_deriv le_rfl
  have I := vertical_endpoint_l2 hu hs
  rw [sub_zero] at I
  have ie : (∫ t in 0..s, (deriv u t)^2) ≤ ∫ t in 0..T, (deriv u t)^2 := by
    rw [intervalIntegral.integral_of_le hs,intervalIntegral.integral_of_le (hs.trans hst)]
    refine setIntegral_mono_set ((hd.pow 2).integrableOn_Ioc) (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    exact Eventually.of_forall fun _ hx ↦ ⟨hx.1, hx.2.trans hst⟩
  have Q := I.trans (mul_le_mul_of_nonneg_left ie hs)
  nlinarith only [Q,sq_nonneg (u 0 - 2*u s)]

#print axioms vertical_endpoint_l2
#print axioms vertical_value_sq_le
end
end WassersteinHarmonicMapUniqueness
