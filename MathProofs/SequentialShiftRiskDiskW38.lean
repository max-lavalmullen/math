import MathProofs.SequentialShiftStateDiskW38
import MathProofs.SequentialGaussianShiftRiskW38

open scoped Topology NNReal
open Set Complex
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1650000

structure ShiftRiskDiskW38 (u z : ℂ) : Prop where
  state : ShiftStateDiskW38 u z
  oracle : |(u*z).im|+(11/4)*|(u^2).im| ≤ 4/11

theorem ShiftRiskDiskW38.flip {u z : ℂ} (h : ShiftRiskDiskW38 u z) :
    ShiftRiskDiskW38 u (-z) :=
  ⟨h.state.flip,by simpa only [mul_neg,Complex.neg_im,abs_neg] using h.oracle⟩

theorem shiftRisk_time_disk_w38 {u : ℂ} {x y : ℝ} (hx : x ∈ Icc 0 1)
    (hy : y ∈ Icc 0 6) (hu : u ∈ Metric.closedBall (x:ℂ) (1/40)) :
    ShiftRiskDiskW38 u (y:ℂ) := by
  have h := shiftState_time_disk_w38 hx hy hu
  rw [Metric.mem_closedBall,dist_eq_norm] at hu
  have hIm := (Complex.abs_im_le_norm (u-(x:ℂ))).trans hu
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at hIm
  have hUre := (Complex.abs_re_le_norm u).trans h.uNorm
  have hU2 : |(u^2).im| ≤ 41/800 := by
    rw [pow_two,Complex.mul_im,show u.re*u.im+u.im*u.re=2*(u.re*u.im) by ring,
      abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_mul]
    have H := mul_le_mul hUre hIm (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 41/40)
    linarith only [H]
  have hUZ : |(u*(y:ℂ)).im| ≤ 3/20 := by
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,abs_mul,abs_of_nonneg hy.1]
    have H := mul_le_mul hIm hy.2 hy.1 (by norm_num : (0:ℝ) ≤ 1/40)
    linarith only [H]
  exact ⟨h,by linarith only [hUZ,hU2]⟩

theorem shiftRisk_obs_disk_w38 {z : ℂ} {x y : ℝ} (hx : x ∈ Icc 0 1)
    (hz : z ∈ Metric.closedBall (y:ℂ) (1/3)) :
    ShiftRiskDiskW38 (x:ℂ) z := by
  refine ⟨shiftState_obs_disk_w38 hx (Metric.closedBall_subset_closedBall (by norm_num) hz),?_⟩
  rw [Metric.mem_closedBall,dist_eq_norm] at hz
  have hzI := (Complex.abs_im_le_norm (z-(y:ℂ))).trans hz
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at hzI
  have hx1 : |x| ≤ 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
  have hz0 : (((x:ℂ)^2).im) = 0 := by simp [←Complex.ofReal_pow]
  rw [hz0,abs_zero,mul_zero,add_zero]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul]
  exact (mul_le_mul hx1 hzI (abs_nonneg _) zero_le_one).trans (by norm_num)

private theorem shiftedOracle_arg_im_w38 {a : ℝ} {u z : ℂ} (ha : |a| ≤ 11/4)
    (h : ShiftRiskDiskW38 u z) :
    |((a:ℂ)*u*(z+(a:ℂ)*u)).im| ≤ 1 := by
  rw [show (a:ℂ)*u*(z+(a:ℂ)*u)=(a:ℂ)*(u*z+(a:ℂ)*u^2) by ring]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    Complex.add_im,abs_mul]
  have H : |(u*z).im+a*(u^2).im| ≤ 4/11 := by
    calc
      _ ≤ |(u*z).im|+|a*(u^2).im| := abs_add_le _ _
      _ ≤ _ := (add_le_add_left (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)) _).trans h.oracle
  exact (mul_le_mul ha H (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 11/4)).trans (by norm_num)

def complexShiftOracleW38 (a u y : ℂ) : ℂ :=
  Complex.tanh (a*u*y)/2

def complexShiftRiskW38 (a b w u z : ℂ) : ℂ :=
  let d (y : ℂ) := complexShiftOracleW38 a u y-complexForecast b w u y
  2*u*complexPhi z*((d (z+a*u))^2+(d (-z+a*u))^2)

theorem complexShiftOracle_ofReal_w38 (a u y : ℝ) (hu : 0 ≤ u) :
    complexShiftOracleW38 a u y = (gaussianOracle a (u^2) y:ℂ) := by
  simp only [complexShiftOracleW38,gaussianOracle,Real.sqrt_sq hu,Complex.ofReal_div,
    Complex.ofReal_tanh,Complex.ofReal_mul,Complex.ofReal_ofNat]

theorem complexShiftRisk_ofReal_w38 (a b w u z : ℝ) (hu : 0 ≤ u) :
    complexShiftRiskW38 a b w u z = (shiftedRiskKernelW38 a b w u z:ℂ) := by
  unfold complexShiftRiskW38 shiftedRiskKernelW38 saddleRiskDiffW38
  dsimp only
  rw [show (z:ℂ)+(a:ℂ)*(u:ℂ) = ((z+a*u:ℝ):ℂ) by push_cast; rfl]
  rw [show -(z:ℂ)+(a:ℂ)*(u:ℂ) = ((-z+a*u:ℝ):ℂ) by push_cast; rfl]
  rw [complexShiftOracle_ofReal_w38 _ _ _ hu,complexShiftOracle_ofReal_w38 _ _ _ hu,
    complexForecast_ofReal _ _ _ _ hu,complexForecast_ofReal _ _ _ _ hu,complexPhi_ofReal]
  push_cast <;> rfl

private theorem differentiableAt_shiftedOracle_w38 {U Y : ℂ → ℂ} {a x : ℂ}
    (hU : DifferentiableAt ℂ U x) (hY : DifferentiableAt ℂ Y x)
    (h : Complex.cosh (a*U x*Y x) ≠ 0) :
    DifferentiableAt ℂ (fun t ↦ complexShiftOracleW38 a (U t) (Y t)) x := by
  simp only [complexShiftOracleW38,Complex.tanh_eq_sinh_div_cosh]
  fun_prop (disch := first | assumption | norm_num)

theorem differentiableAt_complexShiftRisk_w38 {U Z : ℂ → ℂ} {x : ℂ} {a b w : ℝ}
    (ha : |a| ≤ 11/4) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1)
    (hU : DifferentiableAt ℂ U x) (hZ : DifferentiableAt ℂ Z x) (h : ShiftRiskDiskW38 (U x) (Z x)) :
    DifferentiableAt ℂ (fun t ↦ complexShiftRiskW38 a b w (U t) (Z t)) x := by
  have ha' : |a| ≤ 11/2 := ha.trans (by norm_num)
  have hp : DifferentiableAt ℂ (fun t ↦ Z t+(a:ℂ)*U t) x := by fun_prop
  have hm : DifferentiableAt ℂ (fun t ↦ -Z t+(a:ℂ)*U t) x := by fun_prop
  have hDp := differentiableAt_complexForecast hU hp (shiftedForecast_nonzero_w38 ha' hb hw h.state)
  have hDm := differentiableAt_complexForecast hU hm (shiftedForecast_nonzero_w38 ha' hb hw h.flip.state)
  have hOp := differentiableAt_shiftedOracle_w38 hU hp (complex_cosh_nonzero_of_im (shiftedOracle_arg_im_w38 ha h))
  have hOm := differentiableAt_shiftedOracle_w38 hU hm (complex_cosh_nonzero_of_im (shiftedOracle_arg_im_w38 ha h.flip))
  have hPhi : DifferentiableAt ℂ (fun t ↦ complexPhi (Z t)) x := by unfold complexPhi; fun_prop
  unfold complexShiftRiskW38
  dsimp only
  fun_prop (disch := first | assumption | norm_num)

#print axioms differentiableAt_complexShiftRisk_w38
end
end MathProofs.SequentialRobustLearning
