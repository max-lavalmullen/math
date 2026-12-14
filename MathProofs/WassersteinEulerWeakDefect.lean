import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-! Quantitative weak consistency bookkeeping for compact Euler transport.
Local time defects telescope with a bound independent of the mesh count. -/
open MeasureTheory Set
open scoped Interval
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem euler_local_weak_defect {q : ℝ → ℝ} {h p A B C : ℝ}
    (hh : 0 ≤ h) (iq : IntervalIntegrable q volume 0 h)
    (hQ : ∀ s ∈ Icc 0 h, |q s-p| ≤ A+B*s)
    {e : ℝ} (he : |e-h*p| ≤ C*h^2) :
    |(∫ s in 0..h, q s)-e| ≤ A*h+(B/2+C)*h^2 := by
  have ip : IntervalIntegrable (fun _ ↦ p) volume 0 h := intervalIntegrable_const
  have iA : IntervalIntegrable (fun s : ℝ ↦ A+B*s) volume 0 h := by
    exact (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have ia : IntervalIntegrable (fun s ↦ |q s-p|) volume 0 h := (iq.sub ip).norm
  have hv : (∫ s in 0..h, A+B*s) = A*h+B*h^2/2 := by
    have iB : IntervalIntegrable (fun s : ℝ ↦ B*s) volume 0 h :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (intervalIntegrable_const (c := A)) iB,
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id]
    simp only [sub_zero,smul_eq_mul,zero_pow (by decide : 2 ≠ (0:ℕ))]
    ring
  have H0 : |(∫ s in 0..h, q s)-h*p| ≤ A*h+B*h^2/2 := by
    have eq : (∫ s in 0..h, q s)-h*p = ∫ s in 0..h, q s-p := by
      rw [intervalIntegral.integral_sub iq ip, intervalIntegral.integral_const]
      simp only [sub_zero,smul_eq_mul]
    rw [eq]
    calc
      _ ≤ ∫ s in 0..h, |q s-p| := by
        simpa only [Real.norm_eq_abs] using
          (intervalIntegral.norm_integral_le_integral_norm (f := fun s ↦ q s-p) hh)
      _ ≤ ∫ s in 0..h, A+B*s := intervalIntegral.integral_mono_on hh ia iA hQ
      _ = _ := hv
  calc
    _ = |((∫ s in 0..h, q s)-h*p) - (e-h*p)| := by ring_nf
    _ ≤ |(∫ s in 0..h, q s)-h*p| + |e-h*p| := abs_sub _ _
    _ ≤ (A*h+B*h^2/2)+C*h^2 := add_le_add H0 he
    _ = _ := by ring

theorem euler_telescope_mesh_defect (n : ℕ) (X h : ℕ → ℝ) {m A B : ℝ} (bB : 0 ≤ B)
    (hn : ∀ i < n, 0 ≤ h i) (hm : ∀ i < n, h i ≤ m)
    (localBound : ∀ i < n, |X (i+1)-X i| ≤ A*h i+B*(h i)^2) :
    |X n-X 0| ≤ (A+B*m) * ∑ i ∈ Finset.range n, h i := by
  rw [← Finset.sum_range_sub X]
  calc
    _ ≤ ∑ i ∈ Finset.range n, |X (i+1)-X i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i ∈ Finset.range n, (A+B*m)*h i := by
      apply Finset.sum_le_sum
      intro i hi
      have lt : i < n := Finset.mem_range.mp hi
      have h2 : (h i)^2 ≤ m*h i := by
        simpa only [pow_two] using mul_le_mul_of_nonneg_right (hm i lt) (hn i lt)
      exact (localBound i lt).trans (by nlinarith [mul_le_mul_of_nonneg_left h2 bB])
    _ = _ := by rw [Finset.mul_sum]

#print axioms euler_local_weak_defect
#print axioms euler_telescope_mesh_defect
end
end WassersteinHarmonicMapUniqueness
