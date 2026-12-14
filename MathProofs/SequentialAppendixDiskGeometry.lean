import MathProofs.SequentialComplexAppendixKernel
import Mathlib.Data.Complex.ExponentialBounds

/-! Exact coordinate and phase bounds on every real-slice Cauchy disk
needed by the Appendix rectangle. -/
open scoped Topology
open Set Complex
namespace MathProofs.SequentialRobustLearning
noncomputable section

structure OnAppendixDisk (u z : ℂ) : Prop where
  norm_u : ‖u‖ ≤ 101/100
  norm_z : ‖z‖ ≤ 113/8
  im_u : |u.im| ≤ 1/100
  im_z : |z.im| ≤ 1/8
  axis : (u.im = 0 ∧ ‖u‖ ≤ 1) ∨ (z.im = 0 ∧ ‖z‖ ≤ 14)

theorem appendixDisk_time {u : ℂ} {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 14)
    (h : u ∈ Metric.closedBall (x:ℂ) (1/100)) : OnAppendixDisk u y := by
  have hd : ‖u-(x:ℂ)‖ ≤ 1/100 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using h
  refine ⟨?_,?_,?_,by simp,Or.inr ⟨by simp,?_⟩⟩
  · calc
      _ = ‖u-(x:ℂ)+(x:ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖u-(x:ℂ)‖+‖(x:ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]; linarith only [hd,hx.2]
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy.1]; linarith only [hy.2]
  · have H : |u.im| ≤ ‖u-(x:ℂ)‖ := by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using
        Complex.abs_im_le_norm (u-(x:ℂ))
    exact H.trans hd
  · simpa [abs_of_nonneg hy.1] using hy.2

theorem appendixDisk_observation {z : ℂ} {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 14)
    (h : z ∈ Metric.closedBall (y:ℂ) (1/8)) : OnAppendixDisk x z := by
  have hd : ‖z-(y:ℂ)‖ ≤ 1/8 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using h
  refine ⟨?_,?_,by simp,?_,Or.inl ⟨by simp,?_⟩⟩
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]; linarith only [hx.2]
  · calc
      _ = ‖z-(y:ℂ)+(y:ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖z-(y:ℂ)‖+‖(y:ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy.1]; linarith only [hd,hy.2]
  · have H : |z.im| ≤ ‖z-(y:ℂ)‖ := by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using
        Complex.abs_im_le_norm (z-(y:ℂ))
    exact H.trans hd
  · simpa [abs_of_nonneg hx.1] using hx.2

private theorem disk_uz_im {u z : ℂ} (h : OnAppendixDisk u z) : |(u*z).im| ≤ 14/100 := by
  rw [Complex.mul_im]
  rcases h.axis with ⟨hu,hUn⟩|⟨hz,hZn⟩
  · rw [hu,zero_mul,add_zero,abs_mul]
    have hR := (Complex.abs_re_le_norm u).trans hUn
    exact (mul_le_mul hR h.im_z (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · rw [hz,mul_zero,zero_add,abs_mul]
    have hR := (Complex.abs_re_le_norm z).trans hZn
    exact (mul_le_mul h.im_u hR (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem appendixDisk_arg_im {s : ℝ} (hs : |s| ≤ 11/2) {u z : ℂ} (h : OnAppendixDisk u z) :
    |((s:ℂ)*u*z).im| ≤ 1 := by
  rw [mul_assoc,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul]
  exact (mul_le_mul hs (disk_uz_im h) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem appendixDisk_phase_im {b : ℝ} (hb : |b| ≤ 9/4) {u z : ℂ} (h : OnAppendixDisk u z) :
    |(((b:ℂ)^2*u^2/2)).im| ≤ 1 := by
  rw [Complex.div_ofNat_im,←Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero]
  rw [show (u^2).im = u.re*u.im + u.im*u.re by rw [pow_two,Complex.mul_im],
    show b^2*(u.re*u.im+u.im*u.re)/2 = b^2*u.re*u.im by ring,abs_mul,abs_mul,abs_pow]
  have hP := pow_le_pow_left₀ (abs_nonneg b) hb 2
  have hR := (Complex.abs_re_le_norm u).trans h.norm_u
  exact (mul_le_mul (mul_le_mul hP hR (abs_nonneg _) (by norm_num))
    h.im_u (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem appendixDisk_shift_im {a : ℝ} (ha : |a| ≤ 11/2) {u z : ℂ} (h : OnAppendixDisk u z) :
    |(z-(a:ℂ)*u).im| ≤ 1/8 ∧ |(z+(a:ℂ)*u).im| ≤ 1/8 := by
  simp only [Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero]
  rcases h.axis with ⟨hu,_⟩|⟨hz,_⟩
  · simpa [hu] using And.intro h.im_z h.im_z
  · rw [hz,zero_sub,zero_add,abs_neg,abs_mul]
    have H := (mul_le_mul ha h.im_u (abs_nonneg _) (by norm_num)).trans (by norm_num : (11/2:ℝ)*(1/100) ≤ 1/8)
    exact ⟨H,H⟩

theorem appendixDisk_norm_products {a : ℝ} (ha : |a| ≤ 11/2) {u z : ℂ} (h : OnAppendixDisk u z) :
    ‖u*z‖ ≤ 20 ∧ ‖z-(a:ℂ)*u‖ ≤ 20 ∧ ‖z+(a:ℂ)*u‖ ≤ 20 := by
  have H : ‖(a:ℂ)*u‖ ≤ (11/2)*(101/100) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul ha h.norm_u (norm_nonneg _) (by norm_num)
  refine ⟨?_,(norm_sub_le ..).trans ?_,(norm_add_le ..).trans ?_⟩
  · rw [norm_mul]
    exact (mul_le_mul h.norm_u h.norm_z (norm_nonneg _) (by norm_num)).trans (by norm_num)
  all_goals exact (add_le_add h.norm_z H).trans (by norm_num)

theorem appendixDisk_forecast_denominator {b w : ℝ} (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1)
    {u z : ℂ} (h : OnAppendixDisk u z) :
    (2:ℂ)*(Complex.cosh ((b:ℂ)*u*z)+(1-(w:ℂ))/(w:ℂ)*Complex.exp ((b:ℂ)^2*u^2/2)) ≠ 0 := by
  have hc : 0 ≤ (1-w)/w := div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le
  have hb' := hb.trans (by norm_num : (9/4:ℝ) ≤ 11/2)
  simpa only [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one] using
    forecast_complex_denominator_nonzero (appendixDisk_arg_im hb' h) (appendixDisk_phase_im hb h) hc

theorem complexPhi_norm_le_one_of_im {v : ℂ} (hv : |v.im| ≤ 1/8) : ‖complexPhi v‖ ≤ 1 := by
  unfold complexPhi
  rw [norm_div,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hp : 0 < Real.sqrt (2*Real.pi) := by positivity
  apply (div_le_one hp).mpr
  have hQ := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at hQ
  rw [Complex.div_ofNat_re,Complex.neg_re,pow_two,Complex.mul_re]
  have hE : -(v.re*v.re-v.im*v.im)/2 ≤ (1:ℝ)/2 := by nlinarith only [hQ,sq_nonneg v.re]
  have h2 : Real.exp (1/2) ≤ 2 := by
    have H : (Real.exp (1/2))^2 ≤ (2:ℝ)^2 := by
      rw [pow_two,←Real.exp_add,show (1/2:ℝ)+1/2=1 by norm_num]
      linarith [Real.exp_one_lt_d9]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) H
  exact ((Real.exp_le_exp.mpr hE).trans h2).trans
    (by simpa using Real.sqrt_le_sqrt (show (2:ℝ)^2 ≤ 2*Real.pi by linarith [Real.pi_gt_three]))

#print axioms appendixDisk_forecast_denominator
#print axioms complexPhi_norm_le_one_of_im
end
end MathProofs.SequentialRobustLearning
