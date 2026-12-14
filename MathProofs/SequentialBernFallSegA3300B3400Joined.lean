import MathProofs.SequentialBernFallSegA3300B3400Lo0Hi4Certified
import MathProofs.SequentialBernFallSegA3300B3400Lo4Hi10Certified

open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning.BernFallSegA3300B3400Joined
open DyadicBox
set_option maxHeartbeats 10000000

theorem jet_certified {a b w : ℝ}
    (ha : a ∈ Icc ((3300:ℝ)/1000) (3400/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    integratedSaddleJet 1 a b w < 0 := by
  obtain ⟨_,_,_,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have haM : |a| ≤ 4 := by rw [abs_of_nonneg ha0]; exact ha.2.trans (by norm_num)
  have H := split_jet_of_segment_bounds 1 false (by norm_num : (4:ℝ) ∈ Icc 0 6)
    haM hw1 (by norm_num) (by norm_num) (by norm_num)
    (BernRiskShortA3300B3400.segment_certified ha hb hw) (BernFallSegA3300B3400Lo4Hi10.segment_certified ha hb hw)
  simp only [variableSign] at H
  exact H.trans_lt (by norm_num)

#print axioms jet_certified
end MathProofs.SequentialRobustLearning.BernFallSegA3300B3400Joined
