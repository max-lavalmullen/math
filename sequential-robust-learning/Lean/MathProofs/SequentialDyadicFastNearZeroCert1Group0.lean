import MathProofs.SequentialDyadicFastNearZeroCert1Values

namespace MathProofs.SequentialRobustLearning.NearZero
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

namespace FastRows1
theorem row00 : fastRow 1 0 = some (R 0) := by
  decide +kernel

theorem row01 : fastRow 1 1 = some (R 1) := by
  decide +kernel

theorem row02 : fastRow 1 2 = some (R 2) := by
  decide +kernel

theorem row03 : fastRow 1 3 = some (R 3) := by
  decide +kernel


end FastRows1

end MathProofs.SequentialRobustLearning.NearZero
