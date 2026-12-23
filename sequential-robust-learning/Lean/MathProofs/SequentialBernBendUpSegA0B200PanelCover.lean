import MathProofs.SequentialAdjacentJetPanelsW36
import MathProofs.SequentialBernBendUpSegA0B200Lo0Hi4Certified
import MathProofs.SequentialBernBendUpSegA0B200Lo4Hi7Certified

open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning.BernBendUpSegA0B200PanelCover
open DyadicBox
set_option maxHeartbeats 10000000

theorem jet_certified {a b w : ℝ}
    (ha : a ∈ Icc ((0:ℝ)/1000) (200/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    0 < integratedSaddleJet 2 a b w := by
  obtain ⟨_,_,_,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have haM : |a| ≤ 1 := by rw [abs_of_nonneg ha0]; exact ha.2.trans (by norm_num)
  have h0 := BernRiskShortA0B200.segment_certified ha hb hw
  have h1 := BernBendUpSegA0B200Lo4Hi7.segment_certified ha hb hw
  have H := split_jet_of_segment_bounds 2 true (by norm_num : (1:ℝ) ∈ Icc 0 6)
    haM hw1 (by norm_num) (by norm_num) (by norm_num) h0 h1
  simp only [variableSign] at H
  exact neg_lt_zero.mp (H.trans_lt (by norm_num))

#print axioms jet_certified
end MathProofs.SequentialRobustLearning.BernBendUpSegA0B200PanelCover
