import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col14:List (Fin 88×ℤ):=[(22,(4580781744)), (84,(-1009817)), (85,(-1009817)), (86,(-1007207))]
def colDen14:ℕ:=2290390872
theorem colValid14:colValid col14 colDen14 14:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
