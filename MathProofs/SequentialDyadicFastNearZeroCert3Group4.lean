import MathProofs.SequentialDyadicFastNearZeroCert3Values

namespace MathProofs.SequentialRobustLearning.NearZero
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

namespace FastRows3
theorem row16 : fastRow 3 16 = some (R 16) := by
  decide +kernel

theorem row17 : fastRow 3 17 = some (R 17) := by
  decide +kernel

theorem row18 : fastRow 3 18 = some (R 18) := by
  decide +kernel

theorem row19 : fastRow 3 19 = some (R 19) := by
  decide +kernel


end FastRows3

end MathProofs.SequentialRobustLearning.NearZero
