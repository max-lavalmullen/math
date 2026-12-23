import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialOracleNormalizedEnvelopeW45
open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem actual_curvature_upper_of_normalized_narrow_w47 {a l r b w H P L : ℝ}
    (hl : 0 < l) (ha : a ∈ Icc l r) (haM : |a| ≤ 19/10)
    (hb : b ∈ Icc 0 (9/4)) (hw : w ∈ Ioo 0 1)
    (hH : oracleH l ≤ H) (hP : P ≤ oracleSlopePrefix r)
    (hL : L ≤ shiftFixedFirstQuadratureNarrowW47 a b w) :
    integratedSaddleJet 2 a b w ≤ 2*H-3*P/r^4-L+402000/10^9 := by
  have T := actual_curvature_upper_of_normalized_w45 hl ha hb.1 hw hH hP
    (shiftedFixedFirst_from_narrow_rule_w47 haM hb hw hL)
  linarith only [T]

#print axioms actual_curvature_upper_of_normalized_narrow_w47
end
end MathProofs.SequentialRobustLearning
