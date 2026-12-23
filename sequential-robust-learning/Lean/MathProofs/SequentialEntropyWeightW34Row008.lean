import MathProofs.SequentialEntropyWeightW34Values

open Set
namespace MathProofs.SequentialRobustLearning.EntropyWeightW34
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

theorem row008 : weightSumBoxes B W (obsTile (8 : Fin 100)) = some (rows 8) := by
  decide +kernel
#print axioms row008

end MathProofs.SequentialRobustLearning.EntropyWeightW34
