import MathProofs.SequentialTightShiftGeometryW43
import MathProofs.SequentialShiftRiskQuadratureW38
open scoped Topology NNReal
open Set Complex MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 2000000

structure ShiftRiskDiskTightW43 (u z : ℂ) : Prop where
  state : ShiftStateDiskTightW43 u z
  oracle : |(u*z).im|+(11/4)*|(u^2).im| ≤ 4/11

theorem ShiftRiskDiskTightW43.flip {u z : ℂ} (h : ShiftRiskDiskTightW43 u z) :
    ShiftRiskDiskTightW43 u (-z) :=
  ⟨h.state.flip,by simpa only [mul_neg,Complex.neg_im,abs_neg] using h.oracle⟩

theorem shiftRisk_time_disk_tight_w43 {u : ℂ} {x y : ℝ} (hx : x ∈ Icc 0 1)
    (hy : y ∈ Icc 0 6) (hu : u ∈ Metric.closedBall (x:ℂ) (1/33)) :
    ShiftRiskDiskTightW43 u (y:ℂ) := by
  have h := shiftState_time_disk_tight_w43 hx hy (Metric.closedBall_subset_closedBall (by norm_num) hu)
  rw [Metric.mem_closedBall,dist_eq_norm] at hu
  have hIm := (Complex.abs_im_le_norm (u-(x:ℂ))).trans hu
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at hIm
  have hUre := (Complex.abs_re_le_norm u).trans h.uNorm
  have hU2 : |(u^2).im| ≤ 56/891 := by
    rw [pow_two,Complex.mul_im,show u.re*u.im+u.im*u.re=2*(u.re*u.im) by ring,
      abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_mul]
    have H := mul_le_mul hUre hIm (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 28/27)
    linarith only [H]
  have hUZ : |(u*(y:ℂ)).im| ≤ 2/11 := by
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,abs_mul,abs_of_nonneg hy.1]
    have H := mul_le_mul hIm hy.2 hy.1 (by norm_num : (0:ℝ) ≤ 1/33)
    linarith only [H]
  exact ⟨h,by linarith only [hUZ,hU2]⟩

theorem shiftRisk_obs_disk_tight_w43 {z : ℂ} {x y : ℝ} (hx : x ∈ Icc 0 1)
    (hz : z ∈ Metric.closedBall (y:ℂ) (4/11)) :
    ShiftRiskDiskTightW43 (x:ℂ) z := by
  refine ⟨shiftState_obs_disk_tight_w43 hx (Metric.closedBall_subset_closedBall (by norm_num) hz),?_⟩
  rw [Metric.mem_closedBall,dist_eq_norm] at hz
  have hzI := (Complex.abs_im_le_norm (z-(y:ℂ))).trans hz
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at hzI
  have hx1 : |x| ≤ 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
  have hz0 : (((x:ℂ)^2).im) = 0 := by simp [←Complex.ofReal_pow]
  rw [hz0,abs_zero,mul_zero,add_zero]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul]
  exact (mul_le_mul hx1 hzI (abs_nonneg _) zero_le_one).trans (by norm_num)

private theorem shiftedOracle_arg_im_tight_w43 {a : ℝ} {u z : ℂ} (ha : |a| ≤ 27/10)
    (h : ShiftRiskDiskTightW43 u z) :
    |((a:ℂ)*u*(z+(a:ℂ)*u)).im| ≤ 1 := by
  rw [show (a:ℂ)*u*(z+(a:ℂ)*u)=(a:ℂ)*(u*z+(a:ℂ)*u^2) by ring]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    Complex.add_im,abs_mul]
  have H : |(u*z).im+a*(u^2).im| ≤ 4/11 := by
    calc
      _ ≤ |(u*z).im|+|a*(u^2).im| := abs_add_le _ _
      _ ≤ _ := (add_le_add_left (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (ha.trans (by norm_num : (27:ℝ)/10 ≤ 11/4)) (abs_nonneg _)) _).trans h.oracle
  exact (mul_le_mul (ha.trans (by norm_num : (27:ℝ)/10 ≤ 11/4)) H (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 11/4)).trans (by norm_num)

private theorem differentiableAt_shiftedOracle_tight_w43 {U Y : ℂ → ℂ} {a x : ℂ}
    (hU : DifferentiableAt ℂ U x) (hY : DifferentiableAt ℂ Y x)
    (h : Complex.cosh (a*U x*Y x) ≠ 0) :
    DifferentiableAt ℂ (fun t ↦ complexShiftOracleW38 a (U t) (Y t)) x := by
  simp only [complexShiftOracleW38,Complex.tanh_eq_sinh_div_cosh]
  fun_prop (disch := first | assumption | norm_num)

theorem differentiableAt_complexShiftRisk_tight_w43 {U Z : ℂ → ℂ} {x : ℂ} {a b w : ℝ}
    (ha : |a| ≤ 27/10) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1)
    (hU : DifferentiableAt ℂ U x) (hZ : DifferentiableAt ℂ Z x) (h : ShiftRiskDiskTightW43 (U x) (Z x)) :
    DifferentiableAt ℂ (fun t ↦ complexShiftRiskW38 a b w (U t) (Z t)) x := by
  have hp : DifferentiableAt ℂ (fun t ↦ Z t+(a:ℂ)*U t) x := by fun_prop
  have hm : DifferentiableAt ℂ (fun t ↦ -Z t+(a:ℂ)*U t) x := by fun_prop
  have hDp := differentiableAt_complexForecast hU hp (shiftedForecast_nonzero_tight_w43 ha hb hw h.state)
  have hDm := differentiableAt_complexForecast hU hm (shiftedForecast_nonzero_tight_w43 ha hb hw h.flip.state)
  have hOp := differentiableAt_shiftedOracle_tight_w43 hU hp (complex_cosh_nonzero_of_im (shiftedOracle_arg_im_tight_w43 ha h))
  have hOm := differentiableAt_shiftedOracle_tight_w43 hU hm (complex_cosh_nonzero_of_im (shiftedOracle_arg_im_tight_w43 ha h.flip))
  have hPhi : DifferentiableAt ℂ (fun t ↦ complexPhi (Z t)) x := by unfold complexPhi; fun_prop
  unfold complexShiftRiskW38
  dsimp only
  fun_prop (disch := first | assumption | norm_num)

private theorem phi_half_norm_tight_w43 {z : ℂ} (hz : |z.im| ≤ 4/9) : ‖complexPhi z‖ ≤ 1/2 := by
  unfold complexPhi
  rw [norm_div,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (div_le_iff₀ (by positivity : 0 < Real.sqrt (2*Real.pi))).2
  have H := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at H
  rw [Complex.div_ofNat_re,Complex.neg_re,pow_two,Complex.mul_re]
  have hE : -(z.re*z.re-z.im*z.im)/2 ≤ (1:ℝ)/8 := by nlinarith only [H,sq_nonneg z.re]
  have h2 : Real.exp (1/8) ≤ 6/5 := by
    have e : (Real.exp (1/8))^8 ≤ (6/5:ℝ)^8 := by
      rw [←Real.exp_nat_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    exact le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by norm_num) e
  have hs : (12:ℝ)/5 ≤ Real.sqrt (2*Real.pi) := by
    have h := Real.sqrt_le_sqrt (show (12/5:ℝ)^2 ≤ 2*Real.pi by linarith [Real.pi_gt_three])
    simpa only [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 12/5)] using h
  exact ((Real.exp_le_exp.mpr hE).trans h2).trans (by linarith only [hs])

private theorem shifted_oracle_norm_tight_w43 {a : ℝ} {u z : ℂ} (ha : |a| ≤ 27/10)
    (h : ShiftRiskDiskTightW43 u z) :
    ‖complexShiftOracleW38 a u (z+(a:ℂ)*u)‖ ≤ 1 := by
  have hk : |((a:ℂ)*u*(z+(a:ℂ)*u)).im| ≤ 1 := by
    rw [show (a:ℂ)*u*(z+(a:ℂ)*u)=(a:ℂ)*(u*z+(a:ℂ)*u^2) by ring]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      Complex.add_im,abs_mul]
    have H : |(u*z).im+a*(u^2).im| ≤ 4/11 := by
      calc
        _ ≤ |(u*z).im|+|a*(u^2).im| := abs_add_le _ _
        _ ≤ _ := (add_le_add_left (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (ha.trans (by norm_num : (27:ℝ)/10 ≤ 11/4)) (abs_nonneg _)) _).trans h.oracle
    exact (mul_le_mul (ha.trans (by norm_num : (27:ℝ)/10 ≤ 11/4)) H (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 11/4)).trans (by norm_num)
  unfold complexShiftOracleW38
  rw [norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
  exact (div_le_div_of_nonneg_right (complex_tanh_norm_le_two hk) (by norm_num)).trans_eq (by norm_num)

theorem complexShiftRisk_norm_tight_w43 {a b w : ℝ} {u z : ℂ}
    (ha : |a| ≤ 27/10) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) (h : ShiftRiskDiskTightW43 u z) :
    ‖complexShiftRiskW38 a b w u z‖ ≤ 9 := by
  let d (y : ℂ) := complexShiftOracleW38 a u y - complexForecast b w u y
  have hD {v : ℂ} (hg : ShiftRiskDiskTightW43 u v) : ‖d (v+(a:ℂ)*u)^2‖ ≤ 4 := by
    rw [norm_pow]
    have hD' : ‖d (v+(a:ℂ)*u)‖ ≤ (2:ℝ) := by
      refine (norm_sub_le _ _).trans ?_
      have hO := shifted_oracle_norm_tight_w43 ha hg
      have hF := shiftedForecast_norm_tight_w43 ha hb hw hg.state
      exact (add_le_add hO hF).trans_eq (by norm_num)
    exact (pow_le_pow_left₀ (norm_nonneg _) hD' 2).trans_eq (by norm_num)
  have H : ‖(d (z+(a:ℂ)*u))^2+(d (-z+(a:ℂ)*u))^2‖ ≤ 8 :=
    (norm_add_le _ _).trans ((add_le_add (hD h) (hD h.flip)).trans_eq (by norm_num))
  change ‖2*u*complexPhi z*((d (z+(a:ℂ)*u))^2+(d (-z+(a:ℂ)*u))^2)‖ ≤ 9
  rw [norm_mul,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  have hu : 2*‖u‖ ≤ 2*(28/27) := mul_le_mul_of_nonneg_left h.state.uNorm (by norm_num)
  have hp := mul_le_mul hu (phi_half_norm_tight_w43 h.state.zIm) (norm_nonneg _) (by norm_num)
  exact (mul_le_mul hp H (norm_nonneg _) (by norm_num)).trans (by norm_num)

def shiftRiskQuadratureSmallW43 (a b w : ℝ) : ℝ :=
  compositePanelRule 0 1 24 (fun u ↦ compositePanelRule 0 6 12 (shiftedRiskKernelW38 a b w u))

private theorem hasRiskTimeExtension_tight_w43 {a b w z : ℝ} (ha : |a| ≤ 27/10)
    (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) (hz : z ∈ Icc 0 6) {j : ℕ} (hj : j < 24) :
    HasRiskPanelExtensionW38 (fun u ↦ shiftedRiskKernelW38 a b w u z)
      (panelCenter 0 1 24 j) (panelStep 0 1 24/2) 9 := by
  let c := panelCenter 0 1 24 j
  have hc : c ∈ Icc (0:ℝ) 1 := by
    simpa [c] using panelNode_mem (by norm_num : (0:ℝ) ≤ 1) (by decide : 0 < 24) hj
      (x := 0) (by norm_num)
  refine ⟨1/33,(fun u ↦ complexShiftRiskW38 a b w u z),by norm_num,by norm_num [panelStep],?_,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    intro u hu
    exact (differentiableAt_complexShiftRisk_tight_w43 ha hb hw differentiableAt_id
      (differentiableAt_const (z:ℂ))
      (shiftRisk_time_disk_tight_w43 hc hz (Metric.closure_ball_subset_closedBall hu))).differentiableWithinAt
  · intro u hu
    exact complexShiftRisk_norm_tight_w43 ha hb hw
      (shiftRisk_time_disk_tight_w43 hc hz (Metric.sphere_subset_closedBall hu))
  · intro u hu
    have hl := (panelPoint_mem (by norm_num : (0:ℝ) ≤ 1) (by decide : 0 < 24) hj.le).1
    rw [panelPoint_center] at hl
    have hu0 : 0 ≤ u := hl.trans hu.1
    simpa only [Complex.ofReal_re] using (congrArg Complex.re (complexShiftRisk_ofReal_w38 a b w u z hu0)).symm

private theorem hasRiskObsExtension_tight_w43 {a b w u : ℝ} (ha : |a| ≤ 27/10)
    (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) (hu : u ∈ Icc 0 1) {j : ℕ} (_ : j < 12) :
    HasRiskPanelExtensionW38 (shiftedRiskKernelW38 a b w u)
      (panelCenter 0 6 12 j) (panelStep 0 6 12/2) 9 := by
  refine ⟨4/11,(fun z ↦ complexShiftRiskW38 a b w u z),by norm_num,by norm_num [panelStep],?_,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    intro z hz
    exact (differentiableAt_complexShiftRisk_tight_w43 ha hb hw (differentiableAt_const (u:ℂ))
      differentiableAt_id (shiftRisk_obs_disk_tight_w43 hu (Metric.closure_ball_subset_closedBall hz))).differentiableWithinAt
  · intro z hz
    exact complexShiftRisk_norm_tight_w43 ha hb hw
      (shiftRisk_obs_disk_tight_w43 hu (Metric.sphere_subset_closedBall hz))
  · intro z _
    simpa only [Complex.ofReal_re] using (congrArg Complex.re (complexShiftRisk_ofReal_w38 a b w u z hu.1)).symm

theorem shiftedRisk_upper_small_rule_w43 {a b w : ℝ} (ha : |a| ≤ 27/10)
    (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) :
    J a b w ≤ shiftRiskQuadratureSmallW43 a b w+54002/10^8 := by
  have H := tensorPanelRule_error_riskW38 (a:=0) (b:=1) (c:=0) (d:=6) (nx:=24) (ny:=12)
    (Mx:=9) (My:=9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (continuous_shiftedRiskKernel_w38 a b w hw)
    (fun _ hz _ hj ↦ hasRiskTimeExtension_tight_w43 ha hb hw hz hj)
    (fun _ hu _ hj ↦ hasRiskObsExtension_tight_w43 ha hb hw hu hj)
  have E := (abs_le.mp H).2
  have E' : (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..6, shiftedRiskKernelW38 a b w u z) ≤
      shiftRiskQuadratureSmallW43 a b w+54/10^5 := by
    unfold shiftRiskQuadratureSmallW43
    linarith only [E]
  exact (shiftedRisk_rectangle_upper_w38 hw E').trans_eq (by ring)


#print axioms shiftedRisk_upper_small_rule_w43
end
end MathProofs.SequentialRobustLearning
