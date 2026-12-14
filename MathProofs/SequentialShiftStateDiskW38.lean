import MathProofs.SequentialComplexAppendixKernel
import MathProofs.SequentialAppendixDiskGeometry
import MathProofs.SequentialGaussianShiftState

/-! The shifted state kernel has a larger useful complex neighborhood
than the unshifted loss jets. Observation translation leaves the same
Gaussian density in both branches and needs no oracle denominator. -/
open scoped Topology NNReal
open Set Complex
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1600000

structure ShiftStateDiskW38 (u z : ℂ) : Prop where
  uNorm : ‖u‖ ≤ 41/40
  zIm : |z.im| ≤ 2/5
  u2Im : |(u^2).im| ≤ 1/10
  joint : |(u*z).im|+(11/2)*|(u^2).im| ≤ 4/9

theorem ShiftStateDiskW38.flip {u z : ℂ} (h : ShiftStateDiskW38 u z) :
    ShiftStateDiskW38 u (-z) := by
  exact ⟨h.uNorm,by simpa only [Complex.neg_im,abs_neg] using h.zIm,h.u2Im,
    by simpa only [mul_neg,Complex.neg_im,abs_neg] using h.joint⟩

theorem shiftState_time_disk_w38 {u : ℂ} {x y : ℝ} (hx : x ∈ Icc 0 1)
    (hy : y ∈ Icc 0 6) (hu : u ∈ Metric.closedBall (x:ℂ) (1/40)) :
    ShiftStateDiskW38 u (y:ℂ) := by
  rw [Metric.mem_closedBall,dist_eq_norm] at hu
  have hRe := (Complex.abs_re_le_norm (u-(x:ℂ))).trans hu
  have hIm := (Complex.abs_im_le_norm (u-(x:ℂ))).trans hu
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero] at hRe hIm
  have hX : |x| ≤ 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
  have hU : ‖u‖ ≤ 41/40 := calc
    ‖u‖ = ‖u-(x:ℂ)+(x:ℂ)‖ := by rw [sub_add_cancel]
    _ ≤ ‖u-(x:ℂ)‖+|(x:ℝ)| := by simpa only [Complex.norm_real,Real.norm_eq_abs] using
      (norm_add_le (u-(x:ℂ)) (x:ℂ))
    _ ≤ _ := by linarith only [hu,hX]
  have hUre := (Complex.abs_re_le_norm u).trans hU
  have hU2 : |(u^2).im| ≤ 41/800 := by
    rw [pow_two,Complex.mul_im,show u.re*u.im+u.im*u.re=2*(u.re*u.im) by ring,
      abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_mul]
    have H := mul_le_mul hUre hIm (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 41/40)
    linarith only [H]
  have hUZ : |(u*(y:ℂ)).im| ≤ 3/20 := by
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,abs_mul,abs_of_nonneg hy.1]
    have H := mul_le_mul hIm hy.2 hy.1 (by norm_num : (0:ℝ) ≤ 1/40)
    linarith only [H]
  refine ⟨hU,by norm_num,hU2.trans (by norm_num),?_⟩
  linarith only [hUZ,hU2]

theorem shiftState_obs_disk_w38 {z : ℂ} {x y : ℝ} (hx : x ∈ Icc 0 1)
    (hz : z ∈ Metric.closedBall (y:ℂ) (2/5)) :
    ShiftStateDiskW38 (x:ℂ) z := by
  rw [Metric.mem_closedBall,dist_eq_norm] at hz
  have hIm := (Complex.abs_im_le_norm (z-(y:ℂ))).trans hz
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at hIm
  have hX : |x| ≤ 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
  have hUZ : |((x:ℂ)*z).im| ≤ 2/5 := by
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul]
    exact (mul_le_mul hX hIm (abs_nonneg _) zero_le_one).trans_eq (by ring)
  refine ⟨(by simpa only [Complex.norm_real,Real.norm_eq_abs] using hX.trans (by norm_num : (1:ℝ) ≤ 41/40)),
    hIm,?_,?_⟩
  · norm_num [←Complex.ofReal_pow]
  · have hz0 : (((x:ℂ)^2).im) = 0 := by simp [←Complex.ofReal_pow]
    rw [hz0,abs_zero,mul_zero,add_zero]
    exact hUZ.trans (by norm_num)

private theorem shiftedForecast_arg_im_w38 {a b : ℝ} {u z : ℂ}
    (ha : |a| ≤ 11/2) (hb : |b| ≤ 9/4) (h : ShiftStateDiskW38 u z) :
    |((b:ℂ)*u*(z+(a:ℂ)*u)).im| ≤ 1 := by
  rw [show (b:ℂ)*u*(z+(a:ℂ)*u)=(b:ℂ)*(u*z+(a:ℂ)*u^2) by ring]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    Complex.add_im,abs_mul]
  have H : |(u*z).im+a*(u^2).im| ≤ 4/9 := by
    calc
      _ ≤ |(u*z).im|+|a*(u^2).im| := abs_add_le _ _
      _ ≤ _ := (add_le_add_left (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)) _).trans h.joint
  exact (mul_le_mul hb H (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 9/4)).trans (by norm_num)

private theorem shiftedForecast_phase_im_w38 {b : ℝ} {u z : ℂ}
    (hb : |b| ≤ 9/4) (h : ShiftStateDiskW38 u z) :
    |(((b:ℂ)^2*u^2/2)).im| ≤ 1 := by
  rw [show (b:ℂ)^2*u^2/2 = ((b^2/2:ℝ):ℂ)*u^2 by push_cast; ring]
  have H := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at H
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul]
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ b^2/2)]
  have hM := mul_le_mul (by linarith only [H] : b^2/2 ≤ (81:ℝ)/32)
    h.u2Im (abs_nonneg _) (by norm_num)
  exact hM.trans (by norm_num)

theorem shiftedForecast_nonzero_w38 {a b w : ℝ} {u z : ℂ}
    (ha : |a| ≤ 11/2) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) (h : ShiftStateDiskW38 u z) :
    (2:ℂ)*(Complex.cosh ((b:ℂ)*u*(z+(a:ℂ)*u))+
      (1-(w:ℂ))/(w:ℂ)*Complex.exp ((b:ℂ)^2*u^2/2)) ≠ 0 := by
  rw [show (1-(w:ℂ))/(w:ℂ) = (((1-w)/w:ℝ):ℂ) by push_cast; rfl]
  exact forecast_complex_denominator_nonzero (shiftedForecast_arg_im_w38 ha hb h)
    (shiftedForecast_phase_im_w38 hb h) (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le)

theorem shiftedForecast_norm_w38 {a b w : ℝ} {u z : ℂ}
    (ha : |a| ≤ 11/2) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) (h : ShiftStateDiskW38 u z) :
    ‖complexForecast (b:ℂ) (w:ℂ) u (z+(a:ℂ)*u)‖ ≤ 1 := by
  unfold complexForecast
  rw [show (1-(w:ℂ))/(w:ℂ) = (((1-w)/w:ℝ):ℂ) by push_cast; rfl]
  exact complex_forecast_norm_le_one (shiftedForecast_arg_im_w38 ha hb h)
    (shiftedForecast_phase_im_w38 hb h) (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le)

def complexShiftStateW38 (a b w u z : ℂ) : ℂ :=
  2*u*complexPhi z*((1/2-complexForecast b w u (z+a*u))^2+
    (1/2-complexForecast b w u (-z+a*u))^2)

theorem complexShiftState_ofReal_w38 (a b w u z : ℝ) (hu : 0 ≤ u) :
    complexShiftStateW38 a b w u z = (shiftStateKernel a b w u z : ℂ) := by
  unfold complexShiftStateW38 shiftStateKernel
  rw [show (z:ℂ)+(a:ℂ)*(u:ℂ) = ((z+a*u:ℝ):ℂ) by push_cast; rfl]
  rw [show -(z:ℂ)+(a:ℂ)*(u:ℂ) = ((-z+a*u:ℝ):ℂ) by push_cast; rfl]
  rw [complexForecast_ofReal _ _ _ _ hu,complexForecast_ofReal _ _ _ _ hu,complexPhi_ofReal]
  push_cast <;> rfl

theorem differentiableAt_complexShiftState_w38 {U Z : ℂ → ℂ} {x : ℂ} {a b w : ℝ}
    (ha : |a| ≤ 11/2) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1)
    (hU : DifferentiableAt ℂ U x) (hZ : DifferentiableAt ℂ Z x) (h : ShiftStateDiskW38 (U x) (Z x)) :
    DifferentiableAt ℂ (fun t ↦ complexShiftStateW38 a b w (U t) (Z t)) x := by
  have hplus := differentiableAt_complexForecast hU
    (by fun_prop : DifferentiableAt ℂ (fun t ↦ Z t+(a:ℂ)*U t) x)
    (shiftedForecast_nonzero_w38 ha hb hw h)
  have hminus := differentiableAt_complexForecast hU
    (by fun_prop : DifferentiableAt ℂ (fun t ↦ -Z t+(a:ℂ)*U t) x)
    (shiftedForecast_nonzero_w38 ha hb hw h.flip)
  have hPhi : DifferentiableAt ℂ (fun t ↦ complexPhi (Z t)) x := by unfold complexPhi; fun_prop
  unfold complexShiftStateW38
  fun_prop (disch := first | assumption | norm_num)

#print axioms shiftState_time_disk_w38
#print axioms shiftState_obs_disk_w38
#print axioms differentiableAt_complexShiftState_w38
end
end MathProofs.SequentialRobustLearning
