import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col53:List (Fin 88×ℤ):=[(17,(63803745720)), (84,(-18459805)), (85,(-18281165)), (86,(-18281165)), (87,(290017026))]
def colDen53:ℕ:=31901872860
theorem colValid53:colValid col53 colDen53 53:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
