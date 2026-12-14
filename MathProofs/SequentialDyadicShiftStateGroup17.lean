import MathProofs.SequentialDyadicShiftStateValues

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row68 : stateRow 68 = some (R 68) := by decide +kernel

theorem row69 : stateRow 69 = some (R 69) := by decide +kernel

theorem row70 : stateRow 70 = some (R 70) := by decide +kernel

theorem row71 : stateRow 71 = some (R 71) := by decide +kernel

end MathProofs.SequentialRobustLearning.ShiftStateRows
