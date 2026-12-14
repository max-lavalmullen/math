import MathProofs.SequentialTightShiftNormW43
import MathProofs.SequentialFixedStateCurvatureNormW39
import MathProofs.SequentialFixedStateCurvatureTailW39
import MathProofs.SequentialShiftTensorRuleW38
import MathProofs.SequentialCurvaturePointEnvelopeW38
open scoped Topology NNReal
open Set Complex MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1600000

def shiftFixedFirstQuadratureSmallW43 (a b w : ℝ) : ℝ :=
  compositePanelRule 0 1 24 (fun u ↦ compositePanelRule 0 6 12 (shiftedFixedStateFirstW39 a b w u))

private theorem hasShiftFixedTime_small_w43 {a b w z : ℝ} (ha : |a| ≤ 27/10)
    (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) (hz : z ∈ Icc 0 6) {j : ℕ} (hj : j < 24) :
    HasShiftPanelExtensionW38 (fun u ↦ shiftedFixedStateFirstW39 a b w u z)
      (panelCenter 0 1 24 j) (panelStep 0 1 24/2) 625 := by
  let c := panelCenter 0 1 24 j
  have hc : c ∈ Icc (0:ℝ) 1 := by
    simpa [c] using panelNode_mem (by norm_num : (0:ℝ) ≤ 1) (by decide : 0 < 24) hj
      (x := 0) (by norm_num)
  refine ⟨1/27,(fun u ↦ complexShiftedFixedFirstW39 a b w u z),by norm_num,by norm_num [panelStep],?_,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    intro u hu
    exact (differentiableAt_complexShiftedFixedFirst_tight_w43 ha hb hw differentiableAt_id
      (differentiableAt_const (z:ℂ))
      (shiftState_time_disk_tight_w43 hc hz (Metric.closure_ball_subset_closedBall hu))).differentiableWithinAt
  · intro u hu
    exact complexShiftedFixedFirst_norm_tight_w43 ha hb hw
      (shiftState_time_disk_tight_w43 hc hz (Metric.sphere_subset_closedBall hu))
      (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz.1]; linarith only [hz.2])
  · intro u hu
    have hl := (panelPoint_mem (by norm_num : (0:ℝ) ≤ 1) (by decide : 0 < 24) hj.le).1
    rw [panelPoint_center] at hl
    have hu0 : 0 ≤ u := hl.trans hu.1
    simpa only [Complex.ofReal_re] using (congrArg Complex.re (complexShiftedFixedFirst_ofReal_w39 a b w u z hu0 hw)).symm

private theorem hasShiftFixedObs_small_w43 {a b w u : ℝ} (ha : |a| ≤ 27/10)
    (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) (hu : u ∈ Icc 0 1) {j : ℕ} (hj : j < 12) :
    HasShiftPanelExtensionW38 (shiftedFixedStateFirstW39 a b w u)
      (panelCenter 0 6 12 j) (panelStep 0 6 12/2) 625 := by
  let c := panelCenter 0 6 12 j
  have hc : c ∈ Icc (0:ℝ) 6 := by
    simpa [c] using panelNode_mem (by norm_num : (0:ℝ) ≤ 6) (by decide : 0 < 12) hj
      (x := 0) (by norm_num)
  refine ⟨4/9,(fun z ↦ complexShiftedFixedFirstW39 a b w u z),by norm_num,by norm_num [panelStep],?_,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    intro z hz
    exact (differentiableAt_complexShiftedFixedFirst_tight_w43 ha hb hw (differentiableAt_const (u:ℂ))
      differentiableAt_id (shiftState_obs_disk_tight_w43 hu (Metric.closure_ball_subset_closedBall hz))).differentiableWithinAt
  · intro z hz
    have hZ := Metric.sphere_subset_closedBall hz
    refine complexShiftedFixedFirst_norm_tight_w43 ha hb hw (shiftState_obs_disk_tight_w43 hu hZ) ?_
    rw [Metric.mem_closedBall,dist_eq_norm] at hZ
    change ‖z-(c:ℂ)‖ ≤ (4:ℝ)/9 at hZ
    have hc' : ‖(c:ℂ)‖ ≤ 6 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.1]; exact hc.2
    have ht := norm_add_le (z-(c:ℂ)) (c:ℂ)
    rw [sub_add_cancel] at ht
    exact ht.trans (by linarith only [hZ,hc'])
  · intro z _
    simpa only [Complex.ofReal_re] using (congrArg Complex.re (complexShiftedFixedFirst_ofReal_w39 a b w u z hu.1 hw)).symm

theorem shiftedFixedFirst_from_small_rule_w43 {a b w L : ℝ} (ha : |a| ≤ 27/10) (hb : b ∈ Icc 0 (9/4))
    (hw : w ∈ Ioo 0 1) (hL : L ≤ shiftFixedFirstQuadratureSmallW43 a b w) :
    L-39/10^7 ≤ fixedStateJetInt 1 a b w := by
  have hb' : |b| ≤ 9/4 := by simpa only [abs_of_nonneg hb.1] using hb.2
  have H := tensorPanelRule_error_shiftW38 (a:=0) (b:=1) (c:=0) (d:=6) (nx:=24) (ny:=12)
    (Mx:=625) (My:=625)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (continuous_shiftedFixedStateFirst_w39 a b w hw)
    (fun _ hz _ hj ↦ hasShiftFixedTime_small_w43 ha hb' hw hz hj)
    (fun _ hu _ hj ↦ hasShiftFixedObs_small_w43 ha hb' hw hu hj)
  have E := (abs_le.mp H).1
  have E' : L-38/10^7 ≤ ∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..6, shiftedFixedStateFirstW39 a b w u z := by
    unfold shiftFixedFirstQuadratureSmallW43 at hL
    norm_num at E
    linarith only [E,hL]
  have h := shiftedFixedFirst_interval_lower_w39 hb hw E'
  linarith only [h]

theorem actual_curvature_upper_of_small_rule_w43 {a l r b w H P L : ℝ}
    (hl : 0 < l) (ha : a ∈ Icc l r) (hA : |a| ≤ 27/10) (hb : b ∈ Icc 0 (9/4)) (hw : w ∈ Ioo 0 1)
    (hH : oracleH l ≤ H) (hP : P ≤ oracleSlopePrefix l)
    (hL : L ≤ shiftFixedFirstQuadratureSmallW43 a b w) :
    integratedSaddleJet 2 a b w ≤ 2*H-3*P/r^4-L+39/10^7 := by
  have hT := actual_curvature_upper_of_point_oracle_w38 hl ha hb.1 hw hH hP
    (shiftedFixedFirst_from_small_rule_w43 hA hb hw hL)
  linarith only [hT]

#print axioms shiftedFixedFirst_from_small_rule_w43
#print axioms actual_curvature_upper_of_small_rule_w43
end
end MathProofs.SequentialRobustLearning
