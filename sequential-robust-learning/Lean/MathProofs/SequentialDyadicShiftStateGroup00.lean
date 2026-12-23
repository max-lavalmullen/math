import MathProofs.SequentialDyadicShiftStateValues

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row00 : stateRow 0 = some (R 0) := by decide +kernel

theorem row01 : stateRow 1 = some (R 1) := by decide +kernel

theorem row02 : stateRow 2 = some (R 2) := by decide +kernel

theorem row03 : stateRow 3 = some (R 3) := by decide +kernel

end MathProofs.SequentialRobustLearning.ShiftStateRows
