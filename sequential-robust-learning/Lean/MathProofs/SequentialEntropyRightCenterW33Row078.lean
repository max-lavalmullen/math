import MathProofs.SequentialEntropyRightCenterW33Values

open Set
namespace MathProofs.SequentialRobustLearning.EntropyRightCenterW33
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

theorem row078 : entropySumBoxes B W hint (obsTile (78 : Fin 100)) = some (rows 78) := by
  decide +kernel
#print axioms row078

end MathProofs.SequentialRobustLearning.EntropyRightCenterW33
