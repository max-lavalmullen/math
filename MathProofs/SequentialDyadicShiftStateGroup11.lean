import MathProofs.SequentialDyadicShiftStateValues

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row44 : stateRow 44 = some (R 44) := by decide +kernel

theorem row45 : stateRow 45 = some (R 45) := by decide +kernel

theorem row46 : stateRow 46 = some (R 46) := by decide +kernel

theorem row47 : stateRow 47 = some (R 47) := by decide +kernel

end MathProofs.SequentialRobustLearning.ShiftStateRows
