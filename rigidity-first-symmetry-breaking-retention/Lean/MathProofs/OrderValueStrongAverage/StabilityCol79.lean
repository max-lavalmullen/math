import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col79:List (Fin 88×ℤ):=[(69,(3573009760320)), (84,(-215876765)), (85,(-212462560)), (86,(-215828416)), (87,(1341219880))]
def colDen79:ℕ:=1786504880160
theorem colValid79:colValid col79 colDen79 79:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
