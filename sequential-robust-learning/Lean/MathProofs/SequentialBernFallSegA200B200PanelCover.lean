import MathProofs.SequentialAdjacentJetPanelsW36
import MathProofs.SequentialBernFallSegA200B200Lo0Hi1Certified
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Certified
import MathProofs.SequentialBernFallSegA200B200Lo2Hi3Certified
import MathProofs.SequentialBernFallSegA200B200Lo3Hi4Certified
import MathProofs.SequentialBernFallSegA200B200Lo4Hi7Certified

open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200PanelCover
open DyadicBox
set_option maxHeartbeats 10000000

theorem jet_certified {a b w : ℝ}
    (ha : a ∈ Icc ((200:ℝ)/1000) (200/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    integratedSaddleJet 1 a b w < ((-329:ℝ)/6250) := by
  obtain ⟨_,_,_,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have haM : |a| ≤ 1 := by rw [abs_of_nonneg ha0]; exact ha.2.trans (by norm_num)
  have h0 := BernRiskShortA200B200.segment_certified ha hb hw
  have h1 := BernFallSegA200B200Lo1Hi2.segment_certified ha hb hw
  have h2 := BernFallSegA200B200Lo2Hi3.segment_certified ha hb hw
  have h3 := BernFallSegA200B200Lo3Hi4.segment_certified ha hb hw
  have h4 := BernFallSegA200B200Lo4Hi7.segment_certified ha hb hw
  have U3 := signedJetPanel_upper_adjacent 1 false (L:=3) (C:=4) (Z:=7)
    hw1 (by norm_num) (by norm_num) h3 h4
  have U2 := signedJetPanel_upper_adjacent 1 false (L:=2) (C:=3) (Z:=7)
    hw1 (by norm_num) (by norm_num) h2 U3
  have U1 := signedJetPanel_upper_adjacent 1 false (L:=1) (C:=2) (Z:=7)
    hw1 (by norm_num) (by norm_num) h1 U2
  have H := split_jet_of_segment_bounds 1 false (by norm_num : (1:ℝ) ∈ Icc 0 6)
    haM hw1 (by norm_num) (by norm_num) (by norm_num) h0 U1
  simp only [variableSign] at H
  exact H.trans_lt (by norm_num)

#print axioms jet_certified
end MathProofs.SequentialRobustLearning.BernFallSegA200B200PanelCover
