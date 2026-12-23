import MathProofs.SequentialDyadicShiftStateValues

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row40 : stateRow 40 = some (R 40) := by decide +kernel

theorem row41 : stateRow 41 = some (R 41) := by decide +kernel

theorem row42 : stateRow 42 = some (R 42) := by decide +kernel

theorem row43 : stateRow 43 = some (R 43) := by decide +kernel

end MathProofs.SequentialRobustLearning.ShiftStateRows
