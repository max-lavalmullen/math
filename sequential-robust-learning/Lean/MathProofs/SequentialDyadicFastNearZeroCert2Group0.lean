import MathProofs.SequentialDyadicFastNearZeroCert2Values

namespace MathProofs.SequentialRobustLearning.NearZero
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

namespace FastRows2
theorem row00 : fastRow 2 0 = some (R 0) := by
  decide +kernel

theorem row01 : fastRow 2 1 = some (R 1) := by
  decide +kernel

theorem row02 : fastRow 2 2 = some (R 2) := by
  decide +kernel

theorem row03 : fastRow 2 3 = some (R 3) := by
  decide +kernel


end FastRows2

end MathProofs.SequentialRobustLearning.NearZero
