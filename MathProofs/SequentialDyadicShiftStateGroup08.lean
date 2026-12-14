import MathProofs.SequentialDyadicShiftStateValues

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row32 : stateRow 32 = some (R 32) := by decide +kernel

theorem row33 : stateRow 33 = some (R 33) := by decide +kernel

theorem row34 : stateRow 34 = some (R 34) := by decide +kernel

theorem row35 : stateRow 35 = some (R 35) := by decide +kernel

end MathProofs.SequentialRobustLearning.ShiftStateRows
