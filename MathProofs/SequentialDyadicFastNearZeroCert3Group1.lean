import MathProofs.SequentialDyadicFastNearZeroCert3Values

namespace MathProofs.SequentialRobustLearning.NearZero
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

namespace FastRows3
theorem row04 : fastRow 3 4 = some (R 4) := by
  decide +kernel

theorem row05 : fastRow 3 5 = some (R 5) := by
  decide +kernel

theorem row06 : fastRow 3 6 = some (R 6) := by
  decide +kernel

theorem row07 : fastRow 3 7 = some (R 7) := by
  decide +kernel


end FastRows3

end MathProofs.SequentialRobustLearning.NearZero
