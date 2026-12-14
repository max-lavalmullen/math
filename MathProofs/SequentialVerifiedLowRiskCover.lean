import MathProofs.SequentialRiskShortA200B300Certified
import MathProofs.SequentialRiskShortA300B450Certified
import MathProofs.SequentialRiskShortA450B575Certified
import MathProofs.SequentialVariableRiskSlab575775Certified
import MathProofs.SequentialRiskShortA775B925Certified

/-! Join five independently checked full strength boxes, including all
of their shared endpoints. -/
open Set
namespace MathProofs.SequentialRobustLearning

theorem low_risk_cover_certified {a b w : ℝ}
    (ha : a ∈ Icc ((1:ℝ)/5) (925/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    J a b w < (28:ℝ)/1000 := by
  by_cases h₁ : a ≤ (300:ℝ)/1000
  · exact RiskShortA200B300.risk_certified ⟨by linarith only [ha.1],h₁⟩ hb hw
  by_cases h₂ : a ≤ (450:ℝ)/1000
  · exact RiskShortA300B450.risk_certified ⟨(le_of_not_ge h₁),h₂⟩ hb hw
  by_cases h₃ : a ≤ (575:ℝ)/1000
  · exact RiskShortA450B575.risk_certified ⟨(le_of_not_ge h₂),h₃⟩ hb hw
  by_cases h₄ : a ≤ (775:ℝ)/1000
  · exact VariableRiskSlab575775.risk_certified ⟨(le_of_not_ge h₃),h₄⟩ hb hw
  · exact RiskShortA775B925.risk_certified ⟨(le_of_not_ge h₄),ha.2⟩ hb hw

#print axioms low_risk_cover_certified
end MathProofs.SequentialRobustLearning
