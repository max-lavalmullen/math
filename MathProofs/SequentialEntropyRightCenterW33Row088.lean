import MathProofs.SequentialEntropyRightCenterW33Values

open Set
namespace MathProofs.SequentialRobustLearning.EntropyRightCenterW33
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

theorem row088 : entropySumBoxes B W hint (obsTile (88 : Fin 100)) = some (rows 88) := by
  decide +kernel
#print axioms row088

end MathProofs.SequentialRobustLearning.EntropyRightCenterW33
