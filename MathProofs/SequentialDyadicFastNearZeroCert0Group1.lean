import MathProofs.SequentialDyadicFastNearZeroCert0Values

namespace MathProofs.SequentialRobustLearning.NearZero
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

namespace FastRows0
theorem row04 : fastRow 0 4 = some (R 4) := by
  decide +kernel

theorem row05 : fastRow 0 5 = some (R 5) := by
  decide +kernel

theorem row06 : fastRow 0 6 = some (R 6) := by
  decide +kernel

theorem row07 : fastRow 0 7 = some (R 7) := by
  decide +kernel


end FastRows0

end MathProofs.SequentialRobustLearning.NearZero
