import MathProofs.SequentialMiddleMixedSharpCutA2070B2165W54Kept
import MathProofs.SequentialMidpointOracleA2070B2165W46Checked
import MathProofs.SequentialOracleGridW44A2070Packed

open Set
namespace MathProofs.SequentialRobustLearning.MidpointOracleA2070B2165W46.MiddleMixedSharpCutComplete
open MathProofs.SequentialRobustLearning.MiddleMixedSharpCutA2070B2165W54

theorem slab {a b w : ℝ}
    (ha : a ∈ Icc (2070/1000:ℝ) (2165/1000))
    (hb : b ∈ Icc (2211/1000:ℝ) (2212/1000))
    (hw : w ∈ Icc (47865/100000:ℝ) (47877/100000)) :
    integratedSaddleJet 2 a b w < -(527:ℝ)/10^5 :=
  curvature_from_kept_rows ha hb hw OracleGridW44.A2070.checked actual_midpoint_boxes all_kept_rows

#print axioms slab
end MathProofs.SequentialRobustLearning.MidpointOracleA2070B2165W46.MiddleMixedSharpCutComplete
