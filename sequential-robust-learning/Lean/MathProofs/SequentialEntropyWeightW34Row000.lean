import MathProofs.SequentialEntropyWeightW34Values

open Set
namespace MathProofs.SequentialRobustLearning.EntropyWeightW34
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

theorem row000 : weightSumBoxes B W (obsTile (0 : Fin 100)) = some (rows 0) := by
  decide +kernel
#print axioms row000

end MathProofs.SequentialRobustLearning.EntropyWeightW34
