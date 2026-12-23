import MathProofs.SequentialSlopeEntropyLeftW33Values

open Set
namespace MathProofs.SequentialRobustLearning.SlopeEntropyLeftW33
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

theorem row060 : slopeEntropySumBoxes B W hint (obsTile (60 : Fin 100)) = some (rows 60) := by
  decide +kernel
#print axioms row060

end MathProofs.SequentialRobustLearning.SlopeEntropyLeftW33
