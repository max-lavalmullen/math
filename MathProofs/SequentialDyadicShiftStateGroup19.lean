import MathProofs.SequentialDyadicShiftStateValues

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row76 : stateRow 76 = some (R 76) := by decide +kernel

theorem row77 : stateRow 77 = some (R 77) := by decide +kernel

theorem row78 : stateRow 78 = some (R 78) := by decide +kernel

theorem row79 : stateRow 79 = some (R 79) := by decide +kernel

end MathProofs.SequentialRobustLearning.ShiftStateRows
