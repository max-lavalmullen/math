import MathProofs.SequentialDyadicShiftStateValues

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row28 : stateRow 28 = some (R 28) := by decide +kernel

theorem row29 : stateRow 29 = some (R 29) := by decide +kernel

theorem row30 : stateRow 30 = some (R 30) := by decide +kernel

theorem row31 : stateRow 31 = some (R 31) := by decide +kernel

end MathProofs.SequentialRobustLearning.ShiftStateRows
