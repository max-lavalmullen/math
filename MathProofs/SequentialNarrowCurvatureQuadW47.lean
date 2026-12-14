import MathProofs.SequentialLongTensorRuleW44
import MathProofs.SequentialNarrowShiftNormW47
import MathProofs.SequentialFixedStateCurvatureNormW39
import MathProofs.SequentialWeightedCurvatureTailW47
import MathProofs.SequentialShiftTensorRuleW38
import MathProofs.SequentialCurvaturePointEnvelopeW38
open scoped Topology NNReal
open Set Complex MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1600000

private theorem phi_four_bound_w47 : phi 4 ≤ (3/8:ℝ)^8 := by
  have hs : 1 ≤ Real.sqrt (2*Real.pi) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 2*Real.pi by linarith [Real.pi_gt_three])
  have h1 : (8:ℝ)/3 ≤ Real.exp 1 := (by norm_num : (8:ℝ)/3 ≤ 2.7182818283).trans Real.exp_one_gt_d9.le
  have h2 : (Real.exp 1)⁻¹ ≤ (3/8:ℝ) := by
    have h := (inv_le_inv₀ (Real.exp_pos 1) (by norm_num : (0:ℝ) < 8/3)).mpr h1
    convert h using 1 <;> norm_num
  have h3 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_nonneg 1)) h2 8
  unfold phi
  refine (div_le_self (Real.exp_nonneg _) hs).trans ?_
  rw [←Real.exp_neg,←Real.exp_nat_mul] at h3
  convert h3 using 2 <;> norm_num

def shiftFixedFirstQuadratureNarrowW47 (a b w : ℝ) : ℝ :=
  compositePanelRule 0 1 9 (fun u ↦ compositePanelRule 0 4 5 (shiftedFixedStateFirstW39 a b w u))

private theorem hasShiftFixedTime_narrow_w47 {a b w z : ℝ} (ha : |a| ≤ 19/10)
    (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) (hz : z ∈ Icc 0 4) {j : ℕ} (hj : j < 9) :
    HasLongPanelExtensionW44 (fun u ↦ shiftedFixedStateFirstW39 a b w u z)
      (panelCenter 0 1 9 j) (panelStep 0 1 9/2) 5000 := by
  let c := panelCenter 0 1 9 j
  have hc : c ∈ Icc (0:ℝ) 1 := by
    simpa [c] using panelNode_mem (by norm_num : (0:ℝ) ≤ 1) (by decide : 0 < 9) hj
      (x := 0) (by norm_num)
  refine ⟨1/14,(fun u ↦ complexShiftedFixedFirstW39 a b w u z),by norm_num,by norm_num [panelStep],?_,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    intro u hu
    exact (differentiableAt_complexShiftedFixedFirst_narrow_w47 ha hb hw differentiableAt_id
      (differentiableAt_const (z:ℂ))
      (shiftState_time_disk_narrow_w47 hc hz (Metric.closure_ball_subset_closedBall hu))).differentiableWithinAt
  · intro u hu
    exact complexShiftedFixedFirst_norm_narrow_w47 ha hb hw
      (shiftState_time_disk_narrow_w47 hc hz (Metric.sphere_subset_closedBall hu))
      (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz.1]; linarith only [hz.2])
  · intro u hu
    have hl := (panelPoint_mem (by norm_num : (0:ℝ) ≤ 1) (by decide : 0 < 9) hj.le).1
    rw [panelPoint_center] at hl
    have hu0 : 0 ≤ u := hl.trans hu.1
    simpa only [Complex.ofReal_re] using (congrArg Complex.re (complexShiftedFixedFirst_ofReal_w39 a b w u z hu0 hw)).symm

private theorem hasShiftFixedObs_narrow_w47 {a b w u : ℝ} (ha : |a| ≤ 19/10)
    (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) (hu : u ∈ Icc 0 1) {j : ℕ} (hj : j < 5) :
    HasLongPanelExtensionW44 (shiftedFixedStateFirstW39 a b w u)
      (panelCenter 0 4 5 j) (panelStep 0 4 5/2) 5000 := by
  let c := panelCenter 0 4 5 j
  have hc : c ∈ Icc (0:ℝ) 4 := by
    simpa [c] using panelNode_mem (by norm_num : (0:ℝ) ≤ 4) (by decide : 0 < 5) hj
      (x := 0) (by norm_num)
  refine ⟨16/27,(fun z ↦ complexShiftedFixedFirstW39 a b w u z),by norm_num,by norm_num [panelStep],?_,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    intro z hz
    exact (differentiableAt_complexShiftedFixedFirst_narrow_w47 ha hb hw (differentiableAt_const (u:ℂ))
      differentiableAt_id (shiftState_obs_disk_narrow_w47 hu (Metric.closure_ball_subset_closedBall hz))).differentiableWithinAt
  · intro z hz
    have hZ := Metric.sphere_subset_closedBall hz
    refine complexShiftedFixedFirst_norm_narrow_w47 ha hb hw (shiftState_obs_disk_narrow_w47 hu hZ) ?_
    rw [Metric.mem_closedBall,dist_eq_norm] at hZ
    change ‖z-(c:ℂ)‖ ≤ (16:ℝ)/27 at hZ
    have hc' : ‖(c:ℂ)‖ ≤ 4 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.1]; exact hc.2
    have ht := norm_add_le (z-(c:ℂ)) (c:ℂ)
    rw [sub_add_cancel] at ht
    exact ht.trans (by linarith only [hZ,hc'])
  · intro z _
    simpa only [Complex.ofReal_re] using (congrArg Complex.re (complexShiftedFixedFirst_ofReal_w39 a b w u z hu.1 hw)).symm

theorem shiftedFixedFirst_from_narrow_rule_w47 {a b w L : ℝ} (ha : |a| ≤ 19/10) (hb : b ∈ Icc 0 (9/4))
    (hw : w ∈ Ioo 0 1) (hL : L ≤ shiftFixedFirstQuadratureNarrowW47 a b w) :
    L-402000/10^9 ≤ fixedStateJetInt 1 a b w := by
  have hb' : |b| ≤ 9/4 := by simpa only [abs_of_nonneg hb.1] using hb.2
  have H := tensorPanelRule_error_long_w44 (a:=0) (b:=1) (c:=0) (d:=4) (nx:=9) (ny:=5)
    (Mx:=5000) (My:=5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (continuous_shiftedFixedStateFirst_w39 a b w hw)
    (fun _ hz _ hj ↦ hasShiftFixedTime_narrow_w47 ha hb' hw hz hj)
    (fun _ hu _ hj ↦ hasShiftFixedObs_narrow_w47 ha hb' hw hu hj)
  have E := (abs_le.mp H).1
  have E' : L-2000/10^9 ≤ ∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..4, shiftedFixedStateFirstW39 a b w u z := by
    unfold shiftFixedFirstQuadratureNarrowW47 at hL
    norm_num at E
    linarith only [E,hL]
  have h := shiftedFixedFirst_weighted_interval_lower_w47 hb.1
    (by norm_num : (0:ℝ) ≤ 4) hw E'
  have hTail := mul_le_mul (show 2*b ≤ (9:ℝ)/2 by linarith only [hb.2])
    phi_four_bound_w47 (phi_pos _).le (by norm_num : (0:ℝ) ≤ 9/2)
  have e : (2*b*phi 4)/5 ≤ (400000:ℝ)/10^9 :=
    (div_le_div_of_nonneg_right hTail (by norm_num)).trans (by norm_num)
  linarith only [h,e]

theorem actual_curvature_upper_of_narrow_rule_w47 {a l r b w H P L : ℝ}
    (hl : 0 < l) (ha : a ∈ Icc l r) (hA : |a| ≤ 19/10) (hb : b ∈ Icc 0 (9/4)) (hw : w ∈ Ioo 0 1)
    (hH : oracleH l ≤ H) (hP : P ≤ oracleSlopePrefix l)
    (hL : L ≤ shiftFixedFirstQuadratureNarrowW47 a b w) :
    integratedSaddleJet 2 a b w ≤ 2*H-3*P/r^4-L+402000/10^9 := by
  have hT := actual_curvature_upper_of_point_oracle_w38 hl ha hb.1 hw hH hP
    (shiftedFixedFirst_from_narrow_rule_w47 hA hb hw hL)
  linarith only [hT]

#print axioms shiftedFixedFirst_from_narrow_rule_w47
#print axioms actual_curvature_upper_of_narrow_rule_w47
end
end MathProofs.SequentialRobustLearning
