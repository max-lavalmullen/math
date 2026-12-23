import MathProofs.SequentialDyadicShiftStateValues

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row20 : stateRow 20 = some (R 20) := by decide +kernel

theorem row21 : stateRow 21 = some (R 21) := by decide +kernel

theorem row22 : stateRow 22 = some (R 22) := by decide +kernel

theorem row23 : stateRow 23 = some (R 23) := by decide +kernel

end MathProofs.SequentialRobustLearning.ShiftStateRows
