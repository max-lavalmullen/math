import MathProofs.SequentialEntropyWeightW34Values

open Set
namespace MathProofs.SequentialRobustLearning.EntropyWeightW34
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

theorem row011 : weightSumBoxes B W (obsTile (11 : Fin 100)) = some (rows 11) := by
  decide +kernel
#print axioms row011

end MathProofs.SequentialRobustLearning.EntropyWeightW34
