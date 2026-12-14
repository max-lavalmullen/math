import MathProofs.SequentialDyadicShiftStateValues

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row80 : stateRow 80 = some (R 80) := by decide +kernel

theorem row81 : stateRow 81 = some (R 81) := by decide +kernel

theorem row82 : stateRow 82 = some (R 82) := by decide +kernel

theorem row83 : stateRow 83 = some (R 83) := by decide +kernel

end MathProofs.SequentialRobustLearning.ShiftStateRows
