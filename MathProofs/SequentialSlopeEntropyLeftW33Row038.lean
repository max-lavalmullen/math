import MathProofs.SequentialSlopeEntropyLeftW33Values

open Set
namespace MathProofs.SequentialRobustLearning.SlopeEntropyLeftW33
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

theorem row038 : slopeEntropySumBoxes B W hint (obsTile (38 : Fin 100)) = some (rows 38) := by
  decide +kernel
#print axioms row038

end MathProofs.SequentialRobustLearning.SlopeEntropyLeftW33
