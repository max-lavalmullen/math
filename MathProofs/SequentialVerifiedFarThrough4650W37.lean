import MathProofs.SequentialRiskSegA3400B3675Joined
import MathProofs.SequentialRiskSegA3675B3950Joined
import MathProofs.SequentialVerifiedWingsPartialW35

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem verified_far_through_4650_w37 {a b w : ℝ}
    (ha : a ∈ Icc ((3400:ℝ)/1000) (4650/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    J a b w < (27689:ℝ)/10^6 := by
  rcases le_total a (3675/1000) with h₁ | h₁
  · exact RiskSegA3400B3675Joined.jet_certified ⟨ha.1,h₁⟩ hb hw
  · rcases le_total a (3950/1000) with h₂ | h₂
    · exact RiskSegA3675B3950Joined.jet_certified ⟨h₁,h₂⟩ hb hw
    · exact verified_upper_partial_w35 ⟨h₂,ha.2⟩ hb hw

#print axioms verified_far_through_4650_w37
end
end MathProofs.SequentialRobustLearning
