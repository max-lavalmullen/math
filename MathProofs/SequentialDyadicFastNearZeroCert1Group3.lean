import MathProofs.SequentialDyadicFastNearZeroCert1Values

namespace MathProofs.SequentialRobustLearning.NearZero
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

namespace FastRows1
theorem row12 : fastRow 1 12 = some (R 12) := by
  decide +kernel

theorem row13 : fastRow 1 13 = some (R 13) := by
  decide +kernel

theorem row14 : fastRow 1 14 = some (R 14) := by
  decide +kernel

theorem row15 : fastRow 1 15 = some (R 15) := by
  decide +kernel


end FastRows1

end MathProofs.SequentialRobustLearning.NearZero
