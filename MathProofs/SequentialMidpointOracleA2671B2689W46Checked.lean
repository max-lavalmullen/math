import MathProofs.SequentialMidpointOracleA2671B2689W46
import MathProofs.SequentialOracleGridW44A0380Packed
import MathProofs.SequentialOracleGridW44A0585Packed
import MathProofs.SequentialOracleGridW44A0750Packed
import MathProofs.SequentialOracleGridW44A0895Packed
import MathProofs.SequentialOracleGridW44A1045Packed
import MathProofs.SequentialOracleGridW44A1145Packed
import MathProofs.SequentialOracleGridW44A1310Packed
import MathProofs.SequentialOracleGridW44A1530Packed
import MathProofs.SequentialOracleGridW44A1700Packed
import MathProofs.SequentialOracleGridW44A1835Packed
import MathProofs.SequentialOracleGridW44A1955Packed
import MathProofs.SequentialOracleGridW44A2090Packed
import MathProofs.SequentialOracleGridW44A2240Packed
import MathProofs.SequentialOracleGridW44A2375Packed
import MathProofs.SequentialOracleGridW44A2525Packed
import MathProofs.SequentialOracleGridW44A2650Packed

open Set
namespace MathProofs.SequentialRobustLearning.MidpointOracleA2671B2689W46
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 35000000
noncomputable section

theorem actual_midpoint_boxes (j : ℕ) (hj : j < 16) :
    oracleShortBoxW39 (ratio (node j) 1000) = some (HH j) := by
  interval_cases j
  · exact OracleGridW44.A0380.checked
  · exact OracleGridW44.A0585.checked
  · exact OracleGridW44.A0750.checked
  · exact OracleGridW44.A0895.checked
  · exact OracleGridW44.A1045.checked
  · exact OracleGridW44.A1145.checked
  · exact OracleGridW44.A1310.checked
  · exact OracleGridW44.A1530.checked
  · exact OracleGridW44.A1700.checked
  · exact OracleGridW44.A1835.checked
  · exact OracleGridW44.A1955.checked
  · exact OracleGridW44.A2090.checked
  · exact OracleGridW44.A2240.checked
  · exact OracleGridW44.A2375.checked
  · exact OracleGridW44.A2525.checked
  · exact OracleGridW44.A2650.checked

theorem actual_prefix : Pbound ≤ oracleSlopePrefix (2689/1000) :=
  prefix_of_boxes actual_midpoint_boxes

#print axioms actual_prefix
end
end MathProofs.SequentialRobustLearning.MidpointOracleA2671B2689W46
