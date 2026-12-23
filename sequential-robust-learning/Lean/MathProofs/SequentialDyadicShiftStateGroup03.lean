import MathProofs.SequentialDyadicShiftStateValues

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row12 : stateRow 12 = some (R 12) := by decide +kernel

theorem row13 : stateRow 13 = some (R 13) := by decide +kernel

theorem row14 : stateRow 14 = some (R 14) := by decide +kernel

theorem row15 : stateRow 15 = some (R 15) := by decide +kernel

end MathProofs.SequentialRobustLearning.ShiftStateRows
