import MathProofs.SequentialEntropyRightCenterW33Values

open Set
namespace MathProofs.SequentialRobustLearning.EntropyRightCenterW33
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

theorem row080 : entropySumBoxes B W hint (obsTile (80 : Fin 100)) = some (rows 80) := by
  decide +kernel
#print axioms row080

end MathProofs.SequentialRobustLearning.EntropyRightCenterW33
