import MathProofs.SequentialBernRiseSegA1700B1800Lo0Hi4Certified
import MathProofs.SequentialBernRiseSegA1700B1800Lo4Hi8Certified

open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning.BernRiseSegA1700B1800Joined
open DyadicBox
set_option maxHeartbeats 10000000

theorem jet_certified {a b w : ℝ}
    (ha : a ∈ Icc ((1700:ℝ)/1000) (1800/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    0 < integratedSaddleJet 1 a b w := by
  obtain ⟨_,_,_,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have haM : |a| ≤ 2 := by rw [abs_of_nonneg ha0]; exact ha.2.trans (by norm_num)
  have H := split_jet_of_segment_bounds 1 true (by norm_num : (2:ℝ) ∈ Icc 0 6)
    haM hw1 (by norm_num) (by norm_num) (by norm_num)
    (BernRiskShortA1700B1800.segment_certified ha hb hw) (BernRiseSegA1700B1800Lo4Hi8.segment_certified ha hb hw)
  simp only [variableSign] at H
  exact neg_lt_zero.mp (H.trans_lt (by norm_num))

#print axioms jet_certified
end MathProofs.SequentialRobustLearning.BernRiseSegA1700B1800Joined
