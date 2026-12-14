import MathProofs.SequentialAppendixLowRiskW38
import MathProofs.SequentialVerifiedLeftCoverW36
import MathProofs.SequentialVerifiedFarAllW37
import MathProofs.SequentialStateWeightAntitoneW38
import MathProofs.SequentialJointRiskSplitW36

/-! Additional quantitative Appendix risk checks reduce to just two
point values once the needed derivative signs are available. -/
open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem J_antitone_weight_after_atom_w38 {a b l r : ℝ}
    (hb : 0 ≤ b) (hab : b ≤ a) (hl : l ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1) (hlr : l ≤ r) :
    J a b r ≤ J a b l := by
  rw [jointRiskSplit a b r hr,jointRiskSplit a b l hl]
  exact sub_le_sub_right (add_le_add_left (saddleStateError_antitone_weight_w38 hb hab hl hr hlr) _) _

theorem appendix_left_risk_from_point_w38 {a b w : ℝ}
    (ha : a ∈ Icc ((200:ℝ)/1000) (1800/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000))
    (hp : J (1800/1000) b w < (27689:ℝ)/10^6) :
    J a b w < (27689:ℝ)/10^6 := by
  rcases le_total a (1050/1000) with h|h
  · exact (appendix_low_risk_through_1050_w38 ⟨ha.1,h⟩ hb hw).trans (by norm_num)
  · obtain ⟨_,_,_,_,hw0⟩ := ShortLiterals.parameterBoxes hb hw
    have hD : Differentiable ℝ (fun a ↦ J a b w) :=
      fun x ↦ (hasDerivAt_J_eval x b w hw0).differentiableAt
    have hm : StrictMonoOn (fun x ↦ J x b w) (Icc ((1050:ℝ)/1000) (1800/1000)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hD.continuous.continuousOn
      intro x hx
      rw [(hasDerivAt_J_eval x b w hw0).deriv]
      have hx' : x ∈ Ioo ((1050:ℝ)/1000) (1800/1000) := by simpa [interior_Icc] using hx
      exact verified_left_shoulder_w36 ⟨hx'.1.le,hx'.2.le⟩ hb hw
    exact (hm.monotoneOn ⟨h,ha.2⟩ (by norm_num) ha.2).trans_lt hp

theorem appendix_right_risk_from_point_w38 {a b w : ℝ}
    (ha : a ∈ Icc ((2700:ℝ)/1000) (11/2))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000))
    (hS : ∀ t ∈ Ioo ((2700:ℝ)/1000) (3400/1000), integratedSaddleJet 1 t b w < 0)
    (hp : J (2700/1000) b (47865/100000) < (27689:ℝ)/10^6) :
    J a b w < (27689:ℝ)/10^6 := by
  rcases le_total a (3400/1000) with h|h
  · obtain ⟨_,_,hb0,_,hw0⟩ := ShortLiterals.parameterBoxes hb hw
    have hD : Differentiable ℝ (fun a ↦ J a b w) :=
      fun x ↦ (hasDerivAt_J_eval x b w hw0).differentiableAt
    have hm : StrictAntiOn (fun x ↦ J x b w) (Icc ((2700:ℝ)/1000) (3400/1000)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hD.continuous.continuousOn
      intro x hx
      rw [(hasDerivAt_J_eval x b w hw0).deriv]
      exact hS x (by simpa [interior_Icc] using hx)
    have hW := J_antitone_weight_after_atom_w38 (a:=2700/1000) (b:=b) (l:=47865/100000) (r:=w)
      hb0 (by linarith [hb.2]) (by norm_num) hw0 hw.1
    exact ((hm.antitoneOn (by norm_num) ⟨ha.1,h⟩ ha.1).trans hW).trans_lt hp
  · exact verified_far_through_5500_w37 ⟨h,ha.2⟩ hb hw

#print axioms J_antitone_weight_after_atom_w38
#print axioms appendix_left_risk_from_point_w38
#print axioms appendix_right_risk_from_point_w38
end
end MathProofs.SequentialRobustLearning
