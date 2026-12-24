import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col47:List (Fin 88×ℤ):=[(3,(127607491440)), (4,(127607491440)), (5,(-127607491440)), (84,(-115004769)), (85,(-111919169)), (86,(-111919169)), (87,(6380374572))]
def colDen47:ℕ:=127607491440
theorem colValid47:colValid col47 colDen47 47:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
