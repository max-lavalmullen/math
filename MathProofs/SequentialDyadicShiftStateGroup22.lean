import MathProofs.SequentialDyadicShiftStateValues

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row88 : stateRow 88 = some (R 88) := by decide +kernel

theorem row89 : stateRow 89 = some (R 89) := by decide +kernel

theorem row90 : stateRow 90 = some (R 90) := by decide +kernel

theorem row91 : stateRow 91 = some (R 91) := by decide +kernel

end MathProofs.SequentialRobustLearning.ShiftStateRows
