import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col64:List (Fin 88×ℤ):=[(38,(1786504880160)), (39,(1786504880160)), (84,(-502187875)), (85,(-484318220)), (86,(-503801164)), (87,(3866893680))]
def colDen64:ℕ:=1786504880160
theorem colValid64:colValid col64 colDen64 64:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
