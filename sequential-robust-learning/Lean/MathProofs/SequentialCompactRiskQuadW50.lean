import MathProofs.SequentialSmallRiskQuadW43
import MathProofs.SequentialLongTensorRuleW44

open scoped Topology NNReal
open Set Complex MeasureTheory Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 3000000

private theorem phi_four_risk_bound_w50 : phi 4 ≤ (144:ℝ)/10^6 := by
  have hs : (12:ℝ)/5 ≤ Real.sqrt (2*Real.pi) := by
    have h : ((12:ℝ)/5)^2 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
    simpa only [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 12/5)] using Real.sqrt_le_sqrt h
  have hE : (271:ℝ)/100 ≤ Real.exp 1 :=
    (by norm_num : (271:ℝ)/100 ≤ 2.7182818283).trans Real.exp_one_gt_d9.le
  have hInv : (Real.exp 1)⁻¹ ≤ (100:ℝ)/271 := by
    have h := (inv_le_inv₀ (Real.exp_pos 1) (by norm_num : (0:ℝ) < 271/100)).mpr hE
    convert h using 1 <;> norm_num
  have hPow := pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_nonneg 1)) hInv 8
  have hNumer : Real.exp (-(4:ℝ)^2/2) ≤ ((100:ℝ)/271)^8 := by
    rw [show -(4:ℝ)^2/2 = (8:ℕ)*(-1:ℝ) by norm_num,Real.exp_nat_mul,Real.exp_neg]
    exact hPow
  unfold phi
  exact (div_le_div₀ (by positivity : 0 ≤ ((100:ℝ)/271)^8) hNumer (by norm_num) hs).trans (by norm_num)

private theorem shiftedRisk_set_bound_w50 {a b w u : ℝ} (S : Set ℝ)
    (hw : w ∈ Ioo 0 1) (hu : u ∈ Icc 0 1) :
    (∫ z in S, shiftedRiskKernelW38 a b w u z) ≤ ∫ z in S, (4:ℝ)*phi z := by
  have hI : Integrable (shiftedRiskKernelW38 a b w u) (volume.restrict S) :=
    (shiftedRiskKernel_integrable_w38 hw hu).restrict
  have hJ : Integrable (fun z : ℝ ↦ (4:ℝ)*phi z) (volume.restrict S) :=
    (integrable_phi.const_mul 4).restrict
  exact integral_mono hI hJ (fun z ↦ (shiftedRiskKernel_pointwise_w38 (a := a) (z := z) hw hu).2)

private theorem shiftedRisk_four_tail_w50 {a b w u : ℝ} (hw : w ∈ Ioo 0 1) (hu : u ∈ Icc 0 1) :
    (∫ z in Ioi (4:ℝ), shiftedRiskKernelW38 a b w u z) ≤ 144/10^6 := by
  have H := shiftedRisk_set_bound_w50 (a := a) (b := b) (Ioi (4:ℝ)) hw hu
  rw [integral_const_mul] at H
  calc
    _ ≤ _ := H
    _ ≤ 4*(phi 4/4) := mul_le_mul_of_nonneg_left (integral_phi_tail_tangent (by norm_num)) (by norm_num)
    _ = phi 4 := by ring
    _ ≤ _ := phi_four_risk_bound_w50

theorem shiftedRisk_rectangle_upper_four_w50 {a b w C : ℝ} (hw : w ∈ Ioo 0 1)
    (h : (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..4, shiftedRiskKernelW38 a b w u z) ≤ C) :
    J a b w ≤ C+144/10^6 := by
  rw [J_eq_shiftedRisk_w38 a b w hw]
  have hCommon (S : Set ℝ) : IntervalIntegrable
      (fun u ↦ ∫ z in S, shiftedRiskKernelW38 a b w u z) volume (0:ℝ) 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 ?_
    have hM : Measurable (fun u ↦ ∫ z in S, shiftedRiskKernelW38 a b w u z) :=
      (continuous_shiftedRiskKernel_w38 a b w hw).stronglyMeasurable.integral_prod_right'.measurable
    apply (integrable_const (4:ℝ)).mono' hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg
      (fun z ↦ (shiftedRiskKernel_pointwise_w38 (a := a) (z := z) hw hu').1))]
    have hh := shiftedRisk_set_bound_w50 (a := a) (b := b) S hw hu'
    refine hh.trans ?_
    rw [integral_const_mul]
    have hFS : (∫ z in S, phi z) ≤ 1 := calc
      _ ≤ ∫ z, phi z :=
        setIntegral_le_integral integrable_phi (Eventually.of_forall fun z ↦ (phi_pos z).le)
      _ = _ := integral_phi
    simpa using mul_le_mul_of_nonneg_left hFS (by norm_num : (0:ℝ) ≤ 4)
  have hI : IntervalIntegrable (fun u ↦ ∫ z in (0:ℝ)..4, shiftedRiskKernelW38 a b w u z) volume 0 1 := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 4)]
    exact hCommon _
  have hL := hCommon (Ioi (0:ℝ))
  calc
    _ ≤ ∫ u in (0:ℝ)..1, (∫ z in (0:ℝ)..4, shiftedRiskKernelW38 a b w u z) + 144/10^6 := by
      apply intervalIntegral.integral_mono_on zero_le_one hL (hI.add intervalIntegrable_const)
      intro u hu
      have hf := shiftedRiskKernel_integrable_w38 (a := a) (b := b) hw hu
      have hsplit : (∫ z in Ioi (0:ℝ), shiftedRiskKernelW38 a b w u z) =
          (∫ z in Ioc (0:ℝ) 4, shiftedRiskKernelW38 a b w u z) +
            ∫ z in Ioi (4:ℝ), shiftedRiskKernelW38 a b w u z := by
        rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hf.integrableOn hf.integrableOn,
          Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 4)]
      rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 4),hsplit]
      exact add_le_add_left (shiftedRisk_four_tail_w50 hw hu) _
    _ ≤ _ := by
      rw [intervalIntegral.integral_add hI intervalIntegrable_const]
      simpa using add_le_add_right h ((144:ℝ)/10^6)

theorem shiftRisk_time_disk_four_w50 {u : ℂ} {x y : ℝ} (hx : x ∈ Icc 0 1)
    (hy : y ∈ Icc 0 4) (hu : u ∈ Metric.closedBall (x:ℂ) (1/27)) :
    ShiftRiskDiskTightW43 u (y:ℂ) := by
  have h := shiftState_time_disk_tight_w43 hx ⟨hy.1,hy.2.trans (by norm_num)⟩ hu
  rw [Metric.mem_closedBall,dist_eq_norm] at hu
  have hIm := (Complex.abs_im_le_norm (u-(x:ℂ))).trans hu
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at hIm
  have hUre := (Complex.abs_re_le_norm u).trans h.uNorm
  have hU2 : |(u^2).im| ≤ 56/729 := by
    rw [pow_two,Complex.mul_im,show u.re*u.im+u.im*u.re=2*(u.re*u.im) by ring,
      abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_mul]
    have H := mul_le_mul hUre hIm (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 28/27)
    linarith only [H]
  have hUZ : |(u*(y:ℂ)).im| ≤ 4/27 := by
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,abs_mul,abs_of_nonneg hy.1]
    have H := mul_le_mul hIm hy.2 hy.1 (by norm_num : (0:ℝ) ≤ 1/27)
    linarith only [H]
  exact ⟨h,by linarith only [hUZ,hU2]⟩

def shiftRiskQuadratureFourW50 (a b w : ℝ) : ℝ :=
  compositePanelRule 0 1 17 (fun u ↦ compositePanelRule 0 4 7 (shiftedRiskKernelW38 a b w u))

private theorem hasRiskTimeExtension_four_w50 {a b w z : ℝ} (ha : |a| ≤ 27/10)
    (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) (hz : z ∈ Icc 0 4) {j : ℕ} (hj : j < 17) :
    HasLongPanelExtensionW44 (fun u ↦ shiftedRiskKernelW38 a b w u z)
      (panelCenter 0 1 17 j) (panelStep 0 1 17/2) 9 := by
  let c := panelCenter 0 1 17 j
  have hc : c ∈ Icc (0:ℝ) 1 := by
    simpa [c] using panelNode_mem (by norm_num : (0:ℝ) ≤ 1) (by decide : 0 < 17) hj
      (x := 0) (by norm_num)
  refine ⟨1/27,(fun u ↦ complexShiftRiskW38 a b w u z),by norm_num,by norm_num [panelStep],?_,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    intro u hu
    exact (differentiableAt_complexShiftRisk_tight_w43 ha hb hw differentiableAt_id
      (differentiableAt_const (z:ℂ))
      (shiftRisk_time_disk_four_w50 hc hz (Metric.closure_ball_subset_closedBall hu))).differentiableWithinAt
  · intro u hu
    exact complexShiftRisk_norm_tight_w43 ha hb hw
      (shiftRisk_time_disk_four_w50 hc hz (Metric.sphere_subset_closedBall hu))
  · intro u hu
    have hl := (panelPoint_mem (by norm_num : (0:ℝ) ≤ 1) (by decide : 0 < 17) hj.le).1
    rw [panelPoint_center] at hl
    have hu0 : 0 ≤ u := hl.trans hu.1
    simpa only [Complex.ofReal_re] using (congrArg Complex.re (complexShiftRisk_ofReal_w38 a b w u z hu0)).symm

private theorem hasRiskObsExtension_four_w50 {a b w u : ℝ} (ha : |a| ≤ 27/10)
    (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) (hu : u ∈ Icc 0 1) {j : ℕ} (_ : j < 7) :
    HasLongPanelExtensionW44 (shiftedRiskKernelW38 a b w u)
      (panelCenter 0 4 7 j) (panelStep 0 4 7/2) 9 := by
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

theorem shiftedRisk_upper_four_rule_w50 {a b w : ℝ} (ha : |a| ≤ 27/10)
    (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) :
    J a b w ≤ shiftRiskQuadratureFourW50 a b w + (144004:ℝ)/10^9 := by
  have H := tensorPanelRule_error_long_w44 (a:=0) (b:=1) (c:=0) (d:=4) (nx:=17) (ny:=7)
    (Mx:=9) (My:=9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (continuous_shiftedRiskKernel_w38 a b w hw)
    (fun _ hz _ hj ↦ hasRiskTimeExtension_four_w50 ha hb hw hz hj)
    (fun _ hu _ hj ↦ hasRiskObsExtension_four_w50 ha hb hw hu hj)
  have E := (abs_le.mp H).2
  have E' : (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..4, shiftedRiskKernelW38 a b w u z) ≤
      shiftRiskQuadratureFourW50 a b w + (4:ℝ)/10^9 := by
    unfold shiftRiskQuadratureFourW50
    linarith only [E]
  exact (shiftedRisk_rectangle_upper_four_w50 hw E').trans_eq (by ring)

#print axioms shiftedRisk_upper_four_rule_w50
end
end MathProofs.SequentialRobustLearning
