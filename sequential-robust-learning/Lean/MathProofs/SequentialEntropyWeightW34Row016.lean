import MathProofs.SequentialEntropyWeightW34Values

open Set
namespace MathProofs.SequentialRobustLearning.EntropyWeightW34
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

theorem row016 : weightSumBoxes B W (obsTile (16 : Fin 100)) = some (rows 16) := by
  decide +kernel
#print axioms row016

end MathProofs.SequentialRobustLearning.EntropyWeightW34
