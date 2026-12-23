import MathProofs.SequentialDyadicShiftStateValues

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row36 : stateRow 36 = some (R 36) := by decide +kernel

theorem row37 : stateRow 37 = some (R 37) := by decide +kernel

theorem row38 : stateRow 38 = some (R 38) := by decide +kernel

theorem row39 : stateRow 39 = some (R 39) := by decide +kernel

end MathProofs.SequentialRobustLearning.ShiftStateRows
