import MathProofs.SequentialNarrowMixedHalfA1800B1890W51Kept
import MathProofs.SequentialMidpointOracleA1800B1890W46Checked
import MathProofs.SequentialOracleGridW44A1800Packed

open Set
namespace MathProofs.SequentialRobustLearning.MidpointOracleA1800B1890W46.NarrowMixedHalfComplete
open MathProofs.SequentialRobustLearning.NarrowMixedHalfA1800B1890W51

theorem slab {a b w : ℝ}
    (ha : a ∈ Icc (1800/1000:ℝ) (1890/1000))
    (hb : b ∈ Icc (2211/1000:ℝ) (2212/1000))
    (hw : w ∈ Icc (47865/100000:ℝ) (47877/100000)) :
    integratedSaddleJet 2 a b w < -(527:ℝ)/10^5 :=
  curvature_from_kept_rows ha hb hw OracleGridW44.A1800.checked actual_midpoint_boxes all_kept_rows

#print axioms slab
end MathProofs.SequentialRobustLearning.MidpointOracleA1800B1890W46.NarrowMixedHalfComplete
