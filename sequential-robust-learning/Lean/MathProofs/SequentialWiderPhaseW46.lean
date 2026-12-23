import MathProofs.SequentialComplexDiskBounds
open Set Complex
namespace MathProofs.SequentialRobustLearning
noncomputable section

/-- Double angle sharpens the quadratic cosine bound enough to enlarge both Cauchy disks. -/
theorem phase_cos_wide_w46 {x : ℝ} (hx : |x| ≤ 4/3) : (1:ℝ)/5 ≤ Real.cos x := by
  have A := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at A
  have B : (7:ℝ)/9 ≤ Real.cos (x/2) := by
    nlinarith only [A, Real.one_sub_sq_div_two_le_cos (x:=x/2)]
  have C := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/9) B 2
  rw [show x = 2*(x/2) by ring,Real.cos_two_mul]
  nlinarith only [C]

theorem phase_denom_re_wide_w46 {k ph : ℂ} {C : ℝ}
    (hk : |k.im| ≤ 4/3) (hp : |ph.im| ≤ 4/3) (hC : 0 ≤ C) :
    Real.cosh k.re/5 ≤ (Complex.cosh k + (C:ℂ)*Complex.exp ph).re := by
  rw [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    complex_cosh_re_product,Complex.exp_re]
  have H := mul_le_mul_of_nonneg_left (phase_cos_wide_w46 hk) (Real.cosh_pos k.re).le
  have h := mul_nonneg hC (mul_nonneg (Real.exp_nonneg ph.re)
    ((by norm_num : (0:ℝ) ≤ 1/5).trans (phase_cos_wide_w46 hp)))
  linarith only [H,h]

theorem phase_denom_ne_zero_wide_w46 {k ph : ℂ} {C : ℝ}
    (hk : |k.im| ≤ 4/3) (hp : |ph.im| ≤ 4/3) (hC : 0 ≤ C) :
    (2:ℂ)*(Complex.cosh k+(C:ℂ)*Complex.exp ph) ≠ 0 := by
  refine mul_ne_zero (by norm_num) ?_
  intro hz
  have H := phase_denom_re_wide_w46 hk hp hC
  rw [hz,Complex.zero_re] at H
  linarith only [H,Real.cosh_pos k.re]

theorem phase_forecast_norm_wide_w46 {k ph : ℂ} {C : ℝ}
    (hk : |k.im| ≤ 4/3) (hp : |ph.im| ≤ 4/3) (hC : 0 ≤ C) :
    ‖Complex.sinh k/(2*(Complex.cosh k+(C:ℂ)*Complex.exp ph))‖ ≤ 5/2 := by
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (phase_denom_ne_zero_wide_w46 hk hp hC)),
    norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  have H := (phase_denom_re_wide_w46 hk hp hC).trans
    ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  exact (norm_complex_sinh_le_real_cosh k).trans (by linarith only [H])

#print axioms phase_forecast_norm_wide_w46
end
end MathProofs.SequentialRobustLearning
