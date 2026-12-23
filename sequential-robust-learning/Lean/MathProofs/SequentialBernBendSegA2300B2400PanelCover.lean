import MathProofs.SequentialAdjacentJetPanelsW36
import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Certified
import MathProofs.SequentialBernBendSegA2300B2400Lo2Hi4Certified
import MathProofs.SequentialBernBendSegA2300B2400Lo4Hi9Certified

open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning.BernBendSegA2300B2400PanelCover
open DyadicBox
set_option maxHeartbeats 10000000

theorem jet_certified {a b w : ℝ}
    (ha : a ∈ Icc ((2300:ℝ)/1000) (2400/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    integratedSaddleJet 2 a b w < 0 := by
  obtain ⟨_,_,_,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have haM : |a| ≤ 3 := by rw [abs_of_nonneg ha0]; exact ha.2.trans (by norm_num)
  have h0 := BernRiskShortA2300B2400.segment_certified ha hb hw
  have h1 := BernBendSegA2300B2400Lo2Hi4.segment_certified ha hb hw
  have h2 := BernBendSegA2300B2400Lo4Hi9.segment_certified ha hb hw
  have U1 := signedJetPanel_upper_adjacent 2 false (L:=2) (C:=4) (Z:=9)
    hw1 (by norm_num) (by norm_num) h1 h2
  have H := split_jet_of_segment_bounds 2 false (by norm_num : (3:ℝ) ∈ Icc 0 6)
    haM hw1 (by norm_num) (by norm_num) (by norm_num) h0 U1
  simp only [variableSign] at H
  exact H.trans_lt (by norm_num)

#print axioms jet_certified
end MathProofs.SequentialRobustLearning.BernBendSegA2300B2400PanelCover
