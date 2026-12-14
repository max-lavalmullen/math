import MathProofs.SequentialDyadicShiftStateValues

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row72 : stateRow 72 = some (R 72) := by decide +kernel

theorem row73 : stateRow 73 = some (R 73) := by decide +kernel

theorem row74 : stateRow 74 = some (R 74) := by decide +kernel

theorem row75 : stateRow 75 = some (R 75) := by decide +kernel

end MathProofs.SequentialRobustLearning.ShiftStateRows
