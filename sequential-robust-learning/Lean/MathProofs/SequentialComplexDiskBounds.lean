import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Elementary complex estimates used on the two one-variable Cauchy disks
of the Gaussian loss. The deliberately rounded constants leave slack. -/
open scoped Topology
open Set Filter Complex
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem complex_cosh_re_product (z : ℂ) :
    (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im := by
  rw [Complex.cosh,Complex.div_ofNat_re]
  simp only [Complex.add_re,Complex.exp_re,Complex.neg_re,Complex.neg_im,Real.cos_neg]
  rw [Real.cosh_eq]
  ring

theorem norm_complex_sinh_le_real_cosh (z : ℂ) : ‖Complex.sinh z‖ ≤ Real.cosh z.re := by
  rw [Complex.sinh,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num,Real.cosh_eq]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re]

theorem real_cos_ge_half {x : ℝ} (h : |x| ≤ 1) : 1/2 ≤ Real.cos x := by
  have H := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at H
  linarith only [H,Real.one_sub_sq_div_two_le_cos (x := x)]

theorem complex_cosh_norm_ge_half_cosh {z : ℂ} (h : |z.im| ≤ 1) :
    Real.cosh z.re/2 ≤ ‖Complex.cosh z‖ := by
  have H := mul_le_mul_of_nonneg_left (real_cos_ge_half h) (Real.cosh_pos z.re).le
  calc
    _ ≤ (Complex.cosh z).re := by rw [complex_cosh_re_product]; linarith
    _ ≤ _ := (le_abs_self _).trans (Complex.abs_re_le_norm _)

theorem complex_cosh_norm_ge_half {z : ℂ} (h : |z.im| ≤ 1) :
    1/2 ≤ ‖Complex.cosh z‖ :=
  (div_le_div_of_nonneg_right (Real.one_le_cosh _) (by norm_num : (0:ℝ) ≤ 2)).trans
    (complex_cosh_norm_ge_half_cosh h)

theorem complex_cosh_nonzero_of_im {z : ℂ} (h : |z.im| ≤ 1) :
    Complex.cosh z ≠ 0 := by
  intro hz
  have H := complex_cosh_norm_ge_half h
  rw [hz,norm_zero] at H
  norm_num at H

theorem complex_tanh_norm_le_two {z : ℂ} (h : |z.im| ≤ 1) : ‖Complex.tanh z‖ ≤ 2 := by
  rw [Complex.tanh_eq_sinh_div_cosh,norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr (complex_cosh_nonzero_of_im h))).2
  exact (norm_complex_sinh_le_real_cosh z).trans (by linarith only [complex_cosh_norm_ge_half_cosh h])

theorem complex_cosh_inv_sq_norm_le_four {z : ℂ} (h : |z.im| ≤ 1) :
    ‖((Complex.cosh z)^2)⁻¹‖ ≤ 4 := by
  rw [norm_inv,norm_pow]
  have H := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (complex_cosh_norm_ge_half h) 2
  apply (inv_le_comm₀ (by positivity) (by norm_num : (0:ℝ) < 4)).2
  norm_num at H ⊢
  exact H

theorem forecast_complex_denominator_re {k ph : ℂ} {C : ℝ}
    (hk : |k.im| ≤ 1) (hp : |ph.im| ≤ 1) (hC : 0 ≤ C) :
    Real.cosh k.re/2 ≤ (Complex.cosh k + (C:ℂ)*Complex.exp ph).re := by
  rw [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    complex_cosh_re_product,Complex.exp_re]
  have H := mul_le_mul_of_nonneg_left (real_cos_ge_half hk) (Real.cosh_pos k.re).le
  have h := mul_nonneg hC (mul_nonneg (Real.exp_nonneg ph.re) ((by norm_num : (0:ℝ) ≤ 1/2).trans (real_cos_ge_half hp)))
  linarith only [H,h]

theorem forecast_complex_denominator_nonzero {k ph : ℂ} {C : ℝ}
    (hk : |k.im| ≤ 1) (hp : |ph.im| ≤ 1) (hC : 0 ≤ C) :
    (2:ℂ)*(Complex.cosh k+(C:ℂ)*Complex.exp ph) ≠ 0 := by
  refine mul_ne_zero (by norm_num) ?_
  intro hz
  have H := forecast_complex_denominator_re hk hp hC
  rw [hz,Complex.zero_re] at H
  linarith only [H,Real.cosh_pos k.re]

theorem complex_forecast_norm_le_one {k ph : ℂ} {C : ℝ}
    (hk : |k.im| ≤ 1) (hp : |ph.im| ≤ 1) (hC : 0 ≤ C) :
    ‖Complex.sinh k/(2*(Complex.cosh k+(C:ℂ)*Complex.exp ph))‖ ≤ 1 := by
  rw [norm_div,div_le_one (norm_pos_iff.mpr (forecast_complex_denominator_nonzero hk hp hC)),
    norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  have H := (forecast_complex_denominator_re hk hp hC).trans
    ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  exact (norm_complex_sinh_le_real_cosh k).trans (by linarith only [H])

#print axioms complex_tanh_norm_le_two
#print axioms complex_forecast_norm_le_one
end
end MathProofs.SequentialRobustLearning
