import MathProofs.SequentialShiftStateDiskW38
import MathProofs.SequentialShiftTensorRuleW38
import MathProofs.SequentialStateWeightAntitoneW38

open scoped Topology NNReal
open Set MeasureTheory Complex
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1400000

private theorem complexPhi_norm_shift_w38 {z : ℂ} (hz : |z.im| ≤ 2/5) : ‖complexPhi z‖ ≤ 1 := by
  unfold complexPhi
  rw [norm_div,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (div_le_one (by positivity : 0 < Real.sqrt (2*Real.pi))).2
  have H := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at H
  rw [Complex.div_ofNat_re,Complex.neg_re,pow_two,Complex.mul_re]
  have hE : -(z.re*z.re-z.im*z.im)/2 ≤ (1:ℝ)/2 := by nlinarith only [H,sq_nonneg z.re]
  have h2 : Real.exp (1/2) ≤ 2 := by
    have X : (Real.exp (1/2))^2 ≤ (2:ℝ)^2 := by
      rw [pow_two,←Real.exp_add,show (1/2:ℝ)+1/2=1 by norm_num]
      linarith [Real.exp_one_lt_d9]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) X
  exact ((Real.exp_le_exp.mpr hE).trans h2).trans
    (by simpa using Real.sqrt_le_sqrt (show (2:ℝ)^2 ≤ 2*Real.pi by linarith [Real.pi_gt_three]))

private theorem square_shift_report_norm_w38 {d : ℂ} (hd : ‖d‖ ≤ 1) :
    ‖((1:ℂ)/2-d)^2‖ ≤ (3/2:ℝ)^2 := by
  rw [norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  refine (norm_sub_le _ _).trans ?_
  have ht : ‖(1:ℂ)/2‖ = 1/2 := by rw [norm_div,norm_one]; norm_num
  rw [ht]
  linarith only [hd]

theorem complexShiftState_norm_w38 {a b w : ℝ} {u z : ℂ}
    (ha : |a| ≤ 11/2) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) (h : ShiftStateDiskW38 u z) :
    ‖complexShiftStateW38 a b w u z‖ ≤ 10 := by
  let D₁ := complexForecast (b:ℂ) (w:ℂ) u (z+(a:ℂ)*u)
  let D₂ := complexForecast (b:ℂ) (w:ℂ) u (-z+(a:ℂ)*u)
  have h₁ := square_shift_report_norm_w38 (shiftedForecast_norm_w38 ha hb hw h)
  have h₂ := square_shift_report_norm_w38 (shiftedForecast_norm_w38 ha hb hw h.flip)
  have H : ‖((1:ℂ)/2-D₁)^2+((1:ℂ)/2-D₂)^2‖ ≤ (9:ℝ)/2 :=
    (norm_add_le _ _).trans (by linarith only [h₁,h₂])
  change ‖2*u*complexPhi z*(((1:ℂ)/2-D₁)^2+((1:ℂ)/2-D₂)^2)‖ ≤ 10
  rw [norm_mul,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  have hu : 2*‖u‖ ≤ 2*(41/40) := mul_le_mul_of_nonneg_left h.uNorm (by norm_num)
  have hp := mul_le_mul hu (complexPhi_norm_shift_w38 h.zIm) (norm_nonneg _) (by norm_num)
  exact (mul_le_mul hp H (norm_nonneg _) (by norm_num)).trans (by norm_num)

def shiftStateQuadratureW38 (a b w : ℝ) : ℝ :=
  compositePanelRule 0 1 36 (fun u ↦ compositePanelRule 0 6 14 (shiftStateKernel a b w u))

private theorem hasShiftTimeExtension_w38 {a b w z : ℝ} (ha : |a| ≤ 11/2)
    (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) (hz : z ∈ Icc 0 6) {j : ℕ} (hj : j < 36) :
    HasShiftPanelExtensionW38 (fun u ↦ shiftStateKernel a b w u z)
      (panelCenter 0 1 36 j) (panelStep 0 1 36/2) 10 := by
  let c := panelCenter 0 1 36 j
  have hc : c ∈ Icc (0:ℝ) 1 := by
    simpa [c] using panelNode_mem (by norm_num : (0:ℝ) ≤ 1) (by decide : 0 < 36) hj
      (x := 0) (by norm_num)
  refine ⟨1/40,(fun u ↦ complexShiftStateW38 a b w u z),by norm_num,by norm_num [panelStep],?_,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    intro u hu
    exact (differentiableAt_complexShiftState_w38 ha hb hw differentiableAt_id
      (differentiableAt_const (z:ℂ))
      (shiftState_time_disk_w38 hc hz (Metric.closure_ball_subset_closedBall hu))).differentiableWithinAt
  · intro u hu
    exact complexShiftState_norm_w38 ha hb hw
      (shiftState_time_disk_w38 hc hz (Metric.sphere_subset_closedBall hu))
  · intro u hu
    have hl := (panelPoint_mem (by norm_num : (0:ℝ) ≤ 1) (by decide : 0 < 36) hj.le).1
    rw [panelPoint_center] at hl
    have hu0 : 0 ≤ u := hl.trans hu.1
    simpa only [Complex.ofReal_re] using (congrArg Complex.re (complexShiftState_ofReal_w38 a b w u z hu0)).symm

private theorem hasShiftObsExtension_w38 {a b w u : ℝ} (ha : |a| ≤ 11/2)
    (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) (hu : u ∈ Icc 0 1) {j : ℕ} (_ : j < 14) :
    HasShiftPanelExtensionW38 (shiftStateKernel a b w u)
      (panelCenter 0 6 14 j) (panelStep 0 6 14/2) 10 := by
  refine ⟨2/5,(fun z ↦ complexShiftStateW38 a b w u z),by norm_num,by norm_num [panelStep],?_,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    intro z hz
    exact (differentiableAt_complexShiftState_w38 ha hb hw (differentiableAt_const (u:ℂ))
      differentiableAt_id (shiftState_obs_disk_w38 hu (Metric.closure_ball_subset_closedBall hz))).differentiableWithinAt
  · intro z hz
    exact complexShiftState_norm_w38 ha hb hw
      (shiftState_obs_disk_w38 hu (Metric.sphere_subset_closedBall hz))
  · intro z _
    simpa only [Complex.ofReal_re] using (congrArg Complex.re (complexShiftState_ofReal_w38 a b w u z hu.1)).symm

theorem shiftState_bounded_by_rule_w38 {a b w : ℝ} (ha : |a| ≤ 11/2) (hb : |b| ≤ 9/4)
    (hw : w ∈ Ioo 0 1) :
    saddleStateError a b w ≤ shiftStateQuadratureW38 a b w+8/10^8 := by
  have H := tensorPanelRule_error_shiftW38 (a:=0) (b:=1) (c:=0) (d:=6) (nx:=36) (ny:=14)
    (Mx:=10) (My:=10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (continuous_shiftStateKernel a b w hw)
    (fun _ hz _ hj ↦ hasShiftTimeExtension_w38 ha hb hw hz hj)
    (fun _ hu _ hj ↦ hasShiftObsExtension_w38 ha hb hw hu hj)
  have E := (abs_le.mp H).2
  have E' : (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..6, shiftStateKernel a b w u z) ≤
      shiftStateQuadratureW38 a b w+6/10^8 := by
    unfold shiftStateQuadratureW38
    linarith only [E]
  exact (shiftState_rectangle_upper hw E').trans_eq (by ring)

theorem appendix_state_margin_of_shifted_rows_w38 {b w : ℝ}
    (hb : b ∈ Icc (2211/1000 : ℝ) (2212/1000))
    (hw : w ∈ Icc (47865/100000 : ℝ) (47877/100000))
    (hrow : shiftStateQuadratureW38 (11/2) b (47865/100000) < 2466802/10^8) :
    saddleStateError (11/2) b w < 246681/10^7 := by
  have H := shiftState_bounded_by_rule_w38 (a:=11/2) (b:=b) (w:=47865/100000)
    (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 11/2)]) (by rw [abs_of_nonneg (by linarith [hb.1])]; linarith [hb.2]) (by norm_num)
  have h := saddleStateError_antitone_weight_w38 (a:=11/2) (b:=b) (l:=47865/100000) (r:=w)
    (by linarith [hb.1]) (by linarith [hb.2]) (by norm_num)
    ⟨by linarith [hw.1],by linarith [hw.2]⟩ hw.1
  linarith only [h,H,hrow]

#print axioms shiftState_bounded_by_rule_w38
#print axioms appendix_state_margin_of_shifted_rows_w38
end
end MathProofs.SequentialRobustLearning
