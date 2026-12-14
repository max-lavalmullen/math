import MathProofs.SequentialMiddleMixedSharpCutA2263B2353W54Kept
import MathProofs.SequentialMidpointOracleA2263B2353W46Checked
import MathProofs.SequentialOracleGridW44A2263Packed

open Set
namespace MathProofs.SequentialRobustLearning.MidpointOracleA2263B2353W46.MiddleMixedSharpCutComplete
open MathProofs.SequentialRobustLearning.MiddleMixedSharpCutA2263B2353W54

theorem slab {a b w : ℝ}
    (ha : a ∈ Icc (2263/1000:ℝ) (2353/1000))
    (hb : b ∈ Icc (2211/1000:ℝ) (2212/1000))
    (hw : w ∈ Icc (47865/100000:ℝ) (47877/100000)) :
    integratedSaddleJet 2 a b w < -(527:ℝ)/10^5 :=
  curvature_from_kept_rows ha hb hw OracleGridW44.A2263.checked actual_midpoint_boxes all_kept_rows

#print axioms slab
end MathProofs.SequentialRobustLearning.MidpointOracleA2263B2353W46.MiddleMixedSharpCutComplete
