import MathProofs.SequentialSlopeEntropyRightW33Values

open Set
namespace MathProofs.SequentialRobustLearning.SlopeEntropyRightW33
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

theorem row084 : slopeEntropySumBoxes B W hint (obsTile (84 : Fin 100)) = some (rows 84) := by
  decide +kernel
#print axioms row084

end MathProofs.SequentialRobustLearning.SlopeEntropyRightW33
