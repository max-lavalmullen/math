import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col85:List (Fin 88×ℤ):=[(81,(89325244008)), (84,(-8275065)), (85,(-8157379)), (86,(-8265955)), (87,(49460268))]
def colDen85:ℕ:=89325244008
theorem colValid85:colValid col85 colDen85 85:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
