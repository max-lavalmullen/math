import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col75:List (Fin 88×ℤ):=[(61,(25011068322240)), (84,(-1840354761)), (85,(-1807618435)), (86,(-1841272771)), (87,(11842361895))]
def colDen75:ℕ:=12505534161120
theorem colValid75:colValid col75 colDen75 75:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
