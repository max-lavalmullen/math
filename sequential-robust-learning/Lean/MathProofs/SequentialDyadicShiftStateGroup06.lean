import MathProofs.SequentialDyadicShiftStateValues

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row24 : stateRow 24 = some (R 24) := by decide +kernel

theorem row25 : stateRow 25 = some (R 25) := by decide +kernel

theorem row26 : stateRow 26 = some (R 26) := by decide +kernel

theorem row27 : stateRow 27 = some (R 27) := by decide +kernel

end MathProofs.SequentialRobustLearning.ShiftStateRows
