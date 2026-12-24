import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col50:List (Fin 88×ℤ):=[(10,(89325244008)), (11,(89325244008)), (84,(-64456034)), (85,(-63432914)), (86,(-63432914)), (87,(1595093643))]
def colDen50:ℕ:=89325244008
theorem colValid50:colValid col50 colDen50 50:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
