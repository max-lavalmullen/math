import MathProofs.SequentialRiseShortA1050B1150Certified
import MathProofs.SequentialRiseTightA1150B1425Certified
import MathProofs.SequentialRiseSegA1425B1700Joined
import MathProofs.SequentialBernRiseSegA1700B1800Joined
open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem verified_left_shoulder_w36 {a b w : ℝ}
    (ha : a ∈ Icc ((1050:ℝ)/1000) (1800/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    0 < integratedSaddleJet 1 a b w := by
  rcases le_total a (1150/1000) with h₁ | h₁
  · exact RiskShortA1050B1150.jet_certified ⟨ha.1,h₁⟩ hb hw
  rcases le_total a (1425/1000) with h₂ | h₂
  · exact RiskShortA1150B1425.jet_certified ⟨h₁,h₂⟩ hb hw
  rcases le_total a (1700/1000) with h₃ | h₃
  · exact RiseSegA1425B1700Joined.jet_certified ⟨h₂,h₃⟩ hb hw
  exact BernRiseSegA1700B1800Joined.jet_certified ⟨h₃,ha.2⟩ hb hw

#print axioms verified_left_shoulder_w36
end
end MathProofs.SequentialRobustLearning
