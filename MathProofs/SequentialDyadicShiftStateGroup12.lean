import MathProofs.SequentialDyadicShiftStateValues

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row48 : stateRow 48 = some (R 48) := by decide +kernel

theorem row49 : stateRow 49 = some (R 49) := by decide +kernel

theorem row50 : stateRow 50 = some (R 50) := by decide +kernel

theorem row51 : stateRow 51 = some (R 51) := by decide +kernel

end MathProofs.SequentialRobustLearning.ShiftStateRows
