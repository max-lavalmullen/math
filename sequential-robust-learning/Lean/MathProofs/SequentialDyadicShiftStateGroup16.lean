import MathProofs.SequentialDyadicShiftStateValues

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row64 : stateRow 64 = some (R 64) := by decide +kernel

theorem row65 : stateRow 65 = some (R 65) := by decide +kernel

theorem row66 : stateRow 66 = some (R 66) := by decide +kernel

theorem row67 : stateRow 67 = some (R 67) := by decide +kernel

end MathProofs.SequentialRobustLearning.ShiftStateRows
