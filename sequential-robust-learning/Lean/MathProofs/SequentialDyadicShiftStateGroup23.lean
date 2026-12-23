import MathProofs.SequentialDyadicShiftStateValues

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row92 : stateRow 92 = some (R 92) := by decide +kernel

theorem row93 : stateRow 93 = some (R 93) := by decide +kernel

theorem row94 : stateRow 94 = some (R 94) := by decide +kernel

theorem row95 : stateRow 95 = some (R 95) := by decide +kernel

end MathProofs.SequentialRobustLearning.ShiftStateRows
