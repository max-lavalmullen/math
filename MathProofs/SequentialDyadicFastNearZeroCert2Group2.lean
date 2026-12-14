import MathProofs.SequentialDyadicFastNearZeroCert2Values

namespace MathProofs.SequentialRobustLearning.NearZero
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

namespace FastRows2
theorem row08 : fastRow 2 8 = some (R 8) := by
  decide +kernel

theorem row09 : fastRow 2 9 = some (R 9) := by
  decide +kernel

theorem row10 : fastRow 2 10 = some (R 10) := by
  decide +kernel

theorem row11 : fastRow 2 11 = some (R 11) := by
  decide +kernel


end FastRows2

end MathProofs.SequentialRobustLearning.NearZero
