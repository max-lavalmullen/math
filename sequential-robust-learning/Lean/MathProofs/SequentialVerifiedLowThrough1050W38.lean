import MathProofs.SequentialVerifiedLowRiskCover
import MathProofs.SequentialRiskShortA925B1050Certified

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem verified_low_through_1050_w38 {a b w : ℝ}
    (ha : a ∈ Icc (1/5:ℝ) (1050/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    J a b w < (28:ℝ)/1000 := by
  rcases le_total a (925/1000) with h | h
  · exact low_risk_cover_certified ⟨ha.1,h⟩ hb hw
  · exact (RiskShortA925B1050.risk_certified ⟨h,ha.2⟩ hb hw).trans (by norm_num)

#print axioms verified_low_through_1050_w38
end
end MathProofs.SequentialRobustLearning
