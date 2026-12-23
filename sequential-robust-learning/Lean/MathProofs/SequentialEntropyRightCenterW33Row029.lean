import MathProofs.SequentialEntropyRightCenterW33Values

open Set
namespace MathProofs.SequentialRobustLearning.EntropyRightCenterW33
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

theorem row029 : entropySumBoxes B W hint (obsTile (29 : Fin 100)) = some (rows 29) := by
  decide +kernel
#print axioms row029

end MathProofs.SequentialRobustLearning.EntropyRightCenterW33
