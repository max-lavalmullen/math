import MathProofs.SequentialDyadicShiftStateValues

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row08 : stateRow 8 = some (R 8) := by decide +kernel

theorem row09 : stateRow 9 = some (R 9) := by decide +kernel

theorem row10 : stateRow 10 = some (R 10) := by decide +kernel

theorem row11 : stateRow 11 = some (R 11) := by decide +kernel

end MathProofs.SequentialRobustLearning.ShiftStateRows
