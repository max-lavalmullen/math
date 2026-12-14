import MathProofs.SequentialEntropyWeightW34Values

open Set
namespace MathProofs.SequentialRobustLearning.EntropyWeightW34
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

theorem row022 : weightSumBoxes B W (obsTile (22 : Fin 100)) = some (rows 22) := by
  decide +kernel
#print axioms row022

end MathProofs.SequentialRobustLearning.EntropyWeightW34
