import MathProofs.SequentialDyadicShiftStateValues

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem row52 : stateRow 52 = some (R 52) := by decide +kernel

theorem row53 : stateRow 53 = some (R 53) := by decide +kernel

theorem row54 : stateRow 54 = some (R 54) := by decide +kernel

theorem row55 : stateRow 55 = some (R 55) := by decide +kernel

end MathProofs.SequentialRobustLearning.ShiftStateRows
