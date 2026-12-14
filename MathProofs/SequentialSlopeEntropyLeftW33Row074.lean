import MathProofs.SequentialSlopeEntropyLeftW33Values

open Set
namespace MathProofs.SequentialRobustLearning.SlopeEntropyLeftW33
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

theorem row074 : slopeEntropySumBoxes B W hint (obsTile (74 : Fin 100)) = some (rows 74) := by
  decide +kernel
#print axioms row074

end MathProofs.SequentialRobustLearning.SlopeEntropyLeftW33
