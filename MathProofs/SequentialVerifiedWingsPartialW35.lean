import MathProofs.SequentialRiskSegA3950B4225Joined
import MathProofs.SequentialRiskShortA4225B4650Certified
import MathProofs.SequentialRiseShortA1050B1150Certified
import MathProofs.SequentialRiseTightA1150B1425Certified

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem verified_upper_partial_w35 {a b w : ℝ}
    (ha : a ∈ Icc ((3950:ℝ)/1000) (4650/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    J a b w < (27689:ℝ)/10^6 := by
  rcases le_total a (4225/1000) with h | h
  · exact RiskSegA3950B4225Joined.jet_certified ⟨ha.1,h⟩ hb hw
  · exact RiskShortA4225B4650.risk_certified ⟨h,ha.2⟩ hb hw

theorem verified_left_partial_w35 {a b w : ℝ}
    (ha : a ∈ Icc ((1050:ℝ)/1000) (1425/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    0 < integratedSaddleJet 1 a b w := by
  rcases le_total a (1150/1000) with h | h
  · exact RiskShortA1050B1150.jet_certified ⟨ha.1,h⟩ hb hw
  · exact RiskShortA1150B1425.jet_certified ⟨h,ha.2⟩ hb hw

#print axioms verified_upper_partial_w35
#print axioms verified_left_partial_w35
end
end MathProofs.SequentialRobustLearning
