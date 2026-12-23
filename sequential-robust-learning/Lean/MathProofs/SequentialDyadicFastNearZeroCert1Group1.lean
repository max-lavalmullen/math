import MathProofs.SequentialDyadicFastNearZeroCert1Values

namespace MathProofs.SequentialRobustLearning.NearZero
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

namespace FastRows1
theorem row04 : fastRow 1 4 = some (R 4) := by
  decide +kernel

theorem row05 : fastRow 1 5 = some (R 5) := by
  decide +kernel

theorem row06 : fastRow 1 6 = some (R 6) := by
  decide +kernel

theorem row07 : fastRow 1 7 = some (R 7) := by
  decide +kernel


end FastRows1

end MathProofs.SequentialRobustLearning.NearZero
