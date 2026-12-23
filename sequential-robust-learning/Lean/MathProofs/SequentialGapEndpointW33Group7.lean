import MathProofs.SequentialGapEndpointW33Values

open scoped BigOperators
open Set
namespace MathProofs.SequentialRobustLearning.EndpointW33
open DyadicBox
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem group7 (j : Fin 16) :
    gapEndpointCell B W (weightPanelBox 6 128 (112+j)) = some (P (112+j)) := by
  fin_cases j <;> decide +kernel
#print axioms group7

end
end MathProofs.SequentialRobustLearning.EndpointW33
