import MathProofs.SequentialDyadicFastNearZeroCert2Values

namespace MathProofs.SequentialRobustLearning.NearZero
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

namespace FastRows2
theorem row12 : fastRow 2 12 = some (R 12) := by
  decide +kernel

theorem row13 : fastRow 2 13 = some (R 13) := by
  decide +kernel

theorem row14 : fastRow 2 14 = some (R 14) := by
  decide +kernel

theorem row15 : fastRow 2 15 = some (R 15) := by
  decide +kernel


end FastRows2

end MathProofs.SequentialRobustLearning.NearZero
