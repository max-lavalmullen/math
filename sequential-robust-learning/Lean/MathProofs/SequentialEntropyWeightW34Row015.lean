import MathProofs.SequentialEntropyWeightW34Values

open Set
namespace MathProofs.SequentialRobustLearning.EntropyWeightW34
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

theorem row015 : weightSumBoxes B W (obsTile (15 : Fin 100)) = some (rows 15) := by
  decide +kernel
#print axioms row015

end MathProofs.SequentialRobustLearning.EntropyWeightW34
