import MathProofs.SequentialSlopeEntropyLeftW33Values

open Set
namespace MathProofs.SequentialRobustLearning.SlopeEntropyLeftW33
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

theorem row075 : slopeEntropySumBoxes B W hint (obsTile (75 : Fin 100)) = some (rows 75) := by
  decide +kernel
#print axioms row075

end MathProofs.SequentialRobustLearning.SlopeEntropyLeftW33
