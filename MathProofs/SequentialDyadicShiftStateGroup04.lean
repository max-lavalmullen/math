import MathProofs.SequentialDyadicShiftStateValues

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row16 : stateRow 16 = some (R 16) := by decide +kernel

theorem row17 : stateRow 17 = some (R 17) := by decide +kernel

theorem row18 : stateRow 18 = some (R 18) := by decide +kernel

theorem row19 : stateRow 19 = some (R 19) := by decide +kernel

end MathProofs.SequentialRobustLearning.ShiftStateRows
