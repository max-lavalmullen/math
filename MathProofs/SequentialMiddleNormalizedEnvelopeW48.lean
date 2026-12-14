import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialOracleNormalizedEnvelopeW45
open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem actual_curvature_upper_of_normalized_middle_w48 {a l r b w H P L : ℝ}
    (hl : 0 < l) (ha : a ∈ Icc l r) (haM : |a| ≤ 27/10)
    (hb : b ∈ Icc 0 (9/4)) (hw : w ∈ Ioo 0 1)
    (hH : oracleH l ≤ H) (hP : P ≤ oracleSlopePrefix r)
    (hL : L ≤ shiftFixedFirstQuadratureMiddleW48 a b w) :
    integratedSaddleJet 2 a b w ≤ 2*H-3*P/r^4-L+131520/10^9 := by
  have T := actual_curvature_upper_of_normalized_w45 hl ha hb.1 hw hH hP
    (shiftedFixedFirst_from_middle_rule_w48 haM hb hw hL)
  linarith only [T]

#print axioms actual_curvature_upper_of_normalized_middle_w48
end
end MathProofs.SequentialRobustLearning
