import MathProofs.SequentialSlopeEntropyLeftW33Values

open Set
namespace MathProofs.SequentialRobustLearning.SlopeEntropyLeftW33
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

theorem row010 : slopeEntropySumBoxes B W hint (obsTile (10 : Fin 100)) = some (rows 10) := by
  decide +kernel
#print axioms row010

end MathProofs.SequentialRobustLearning.SlopeEntropyLeftW33
