import MathProofs.SequentialMidpointOracleA1800B1890W46
import MathProofs.SequentialOracleGridW44A0900Packed
import MathProofs.SequentialOracleGridW44A1340Packed
import MathProofs.SequentialOracleGridW44A1730Packed

open Set
namespace MathProofs.SequentialRobustLearning.MidpointOracleA1800B1890W46
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 35000000
noncomputable section

theorem actual_midpoint_boxes (j : ℕ) (hj : j < 3) :
    oracleShortBoxW39 (ratio (node j) 1000) = some (HH j) := by
  interval_cases j
  · exact OracleGridW44.A0900.checked
  · exact OracleGridW44.A1340.checked
  · exact OracleGridW44.A1730.checked

theorem actual_prefix : Pbound ≤ oracleSlopePrefix (1890/1000) :=
  prefix_of_boxes actual_midpoint_boxes

#print axioms actual_prefix
end
end MathProofs.SequentialRobustLearning.MidpointOracleA1800B1890W46
