import MathProofs.SequentialEntropyRightCenterW33Values

open Set
namespace MathProofs.SequentialRobustLearning.EntropyRightCenterW33
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

theorem row021 : entropySumBoxes B W hint (obsTile (21 : Fin 100)) = some (rows 21) := by
  decide +kernel
#print axioms row021

end MathProofs.SequentialRobustLearning.EntropyRightCenterW33
