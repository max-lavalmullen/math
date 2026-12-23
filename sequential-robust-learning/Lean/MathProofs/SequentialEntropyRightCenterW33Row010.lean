import MathProofs.SequentialEntropyRightCenterW33Values

open Set
namespace MathProofs.SequentialRobustLearning.EntropyRightCenterW33
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

theorem row010 : entropySumBoxes B W hint (obsTile (10 : Fin 100)) = some (rows 10) := by
  decide +kernel
#print axioms row010

end MathProofs.SequentialRobustLearning.EntropyRightCenterW33
