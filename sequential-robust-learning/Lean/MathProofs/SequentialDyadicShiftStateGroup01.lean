import MathProofs.SequentialDyadicShiftStateValues

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row04 : stateRow 4 = some (R 4) := by decide +kernel

theorem row05 : stateRow 5 = some (R 5) := by decide +kernel

theorem row06 : stateRow 6 = some (R 6) := by decide +kernel

theorem row07 : stateRow 7 = some (R 7) := by decide +kernel

end MathProofs.SequentialRobustLearning.ShiftStateRows
