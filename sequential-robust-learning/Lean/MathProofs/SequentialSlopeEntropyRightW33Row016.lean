import MathProofs.SequentialSlopeEntropyRightW33Values

open Set
namespace MathProofs.SequentialRobustLearning.SlopeEntropyRightW33
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

theorem row016 : slopeEntropySumBoxes B W hint (obsTile (16 : Fin 100)) = some (rows 16) := by
  decide +kernel
#print axioms row016

end MathProofs.SequentialRobustLearning.SlopeEntropyRightW33
