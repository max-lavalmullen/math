import MathProofs.SequentialEntropyRightCenterW33Values

open Set
namespace MathProofs.SequentialRobustLearning.EntropyRightCenterW33
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

theorem row036 : entropySumBoxes B W hint (obsTile (36 : Fin 100)) = some (rows 36) := by
  decide +kernel
#print axioms row036

end MathProofs.SequentialRobustLearning.EntropyRightCenterW33
