import MathProofs.SequentialEntropyWeightW34Values

open Set
namespace MathProofs.SequentialRobustLearning.EntropyWeightW34
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

theorem row020 : weightSumBoxes B W (obsTile (20 : Fin 100)) = some (rows 20) := by
  decide +kernel
#print axioms row020

end MathProofs.SequentialRobustLearning.EntropyWeightW34
