import MathProofs.SequentialDyadicShiftStateValues

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row60 : stateRow 60 = some (R 60) := by decide +kernel

theorem row61 : stateRow 61 = some (R 61) := by decide +kernel

theorem row62 : stateRow 62 = some (R 62) := by decide +kernel

theorem row63 : stateRow 63 = some (R 63) := by decide +kernel

end MathProofs.SequentialRobustLearning.ShiftStateRows
