import MathProofs.SequentialRiskSegA3950B4225Lo0Hi4Certified
import MathProofs.SequentialRiskSegA3950B4225Lo4Hi11Certified

open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning.RiskSegA3950B4225Joined
open DyadicBox
set_option maxHeartbeats 10000000

theorem jet_certified {a b w : ℝ}
    (ha : a ∈ Icc ((3950:ℝ)/1000) (4225/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    J a b w < (27689:ℝ)/10^6 := by
  obtain ⟨_,_,_,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have haM : |a| ≤ 5 := by rw [abs_of_nonneg ha0]; exact ha.2.trans (by norm_num)
  have H := split_jet_of_segment_bounds 0 false (by norm_num : (5:ℝ) ∈ Icc 0 6)
    haM hw1 (by norm_num) (by norm_num) (by norm_num)
    (RiskShortA3950B4225.segment_certified ha hb hw) (RiskSegA3950B4225Lo4Hi11.segment_certified ha hb hw)
  simp only [variableSign,integratedSaddleJet_zero_eq_J a b w hw1] at H
  exact H.trans_lt (by norm_num)

#print axioms jet_certified
end MathProofs.SequentialRobustLearning.RiskSegA3950B4225Joined
