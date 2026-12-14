import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Certified
import MathProofs.SequentialBernBendSegA2000B2200Lo4Hi9Certified

open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning.BernBendSegA2000B2200Joined
open DyadicBox
set_option maxHeartbeats 10000000

theorem jet_certified {a b w : ℝ}
    (ha : a ∈ Icc ((2000:ℝ)/1000) (2200/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    integratedSaddleJet 2 a b w < 0 := by
  obtain ⟨_,_,_,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have haM : |a| ≤ 3 := by rw [abs_of_nonneg ha0]; exact ha.2.trans (by norm_num)
  have H := split_jet_of_segment_bounds 2 false (by norm_num : (3:ℝ) ∈ Icc 0 6)
    haM hw1 (by norm_num) (by norm_num) (by norm_num)
    (BernRiskShortA2000B2200.segment_certified ha hb hw) (BernBendSegA2000B2200Lo4Hi9.segment_certified ha hb hw)
  simp only [variableSign] at H
  exact H.trans_lt (by norm_num)

#print axioms jet_certified
end MathProofs.SequentialRobustLearning.BernBendSegA2000B2200Joined
