import MathProofs.SequentialVerifiedFarThrough4650W37
import MathProofs.SequentialRiskShortA4650B5500Certified
import MathProofs.SequentialDyadicShiftStateCertified

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem verified_far_through_5500_w37 {a b w : ℝ}
    (ha : a ∈ Icc ((3400:ℝ)/1000) (11/2))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    J a b w < (27689:ℝ)/10^6 := by
  rcases le_total a (4650/1000) with h | h
  · exact verified_far_through_4650_w37 ⟨ha.1,h⟩ hb hw
  · exact RiskShortA4650B5500.risk_certified ⟨h,by linarith only [ha.2]⟩ hb hw

theorem verified_far_unbounded_w37 {a b w : ℝ}
    (ha : (3400:ℝ)/1000 ≤ a)
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    J a b w < (28:ℝ)/1000 := by
  rcases le_total a (11/2) with h | h
  · exact (verified_far_through_5500_w37 ⟨ha,h⟩ hb hw).trans (by norm_num)
  · obtain ⟨_,_,hb0,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
    exact ((J_le_saddleStateError a b w hw1).trans
      (saddleStateError_antitone h hb0 hw1)).trans_lt (ShiftStateRows.state_cutoff_certified hb hw)

#print axioms verified_far_through_5500_w37
#print axioms verified_far_unbounded_w37
end
end MathProofs.SequentialRobustLearning
