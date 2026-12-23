import MathProofs.SequentialDyadicFastNearZeroCert0Values

namespace MathProofs.SequentialRobustLearning.NearZero
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

namespace FastRows0
theorem row08 : fastRow 0 8 = some (R 8) := by
  decide +kernel

theorem row09 : fastRow 0 9 = some (R 9) := by
  decide +kernel

theorem row10 : fastRow 0 10 = some (R 10) := by
  decide +kernel

theorem row11 : fastRow 0 11 = some (R 11) := by
  decide +kernel


end FastRows0

end MathProofs.SequentialRobustLearning.NearZero
