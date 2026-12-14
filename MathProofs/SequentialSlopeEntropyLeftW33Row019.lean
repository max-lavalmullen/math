import MathProofs.SequentialSlopeEntropyLeftW33Values

open Set
namespace MathProofs.SequentialRobustLearning.SlopeEntropyLeftW33
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

theorem row019 : slopeEntropySumBoxes B W hint (obsTile (19 : Fin 100)) = some (rows 19) := by
  decide +kernel
#print axioms row019

end MathProofs.SequentialRobustLearning.SlopeEntropyLeftW33
