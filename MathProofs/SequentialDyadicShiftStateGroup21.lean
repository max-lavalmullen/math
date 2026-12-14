import MathProofs.SequentialDyadicShiftStateValues

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row84 : stateRow 84 = some (R 84) := by decide +kernel

theorem row85 : stateRow 85 = some (R 85) := by decide +kernel

theorem row86 : stateRow 86 = some (R 86) := by decide +kernel

theorem row87 : stateRow 87 = some (R 87) := by decide +kernel

end MathProofs.SequentialRobustLearning.ShiftStateRows
