import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col73:List (Fin 88×ℤ):=[(57,(27690825642480)), (84,(-2264154223)), (85,(-2220492521)), (86,(-2266215289)), (87,(14887540668))]
def colDen73:ℕ:=13845412821240
theorem colValid73:colValid col73 colDen73 73:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
