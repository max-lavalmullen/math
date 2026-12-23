import MathProofs.SequentialDyadicShiftStateValues

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row56 : stateRow 56 = some (R 56) := by decide +kernel

theorem row57 : stateRow 57 = some (R 57) := by decide +kernel

theorem row58 : stateRow 58 = some (R 58) := by decide +kernel

theorem row59 : stateRow 59 = some (R 59) := by decide +kernel

end MathProofs.SequentialRobustLearning.ShiftStateRows
