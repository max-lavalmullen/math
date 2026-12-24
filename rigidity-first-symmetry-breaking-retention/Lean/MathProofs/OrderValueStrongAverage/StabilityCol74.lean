import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col74:List (Fin 88×ℤ):=[(59,(110763302569920)), (84,(-8586186560)), (85,(-8427507480)), (86,(-8592197832)), (87,(55828277505))]
def colDen74:ℕ:=55381651284960
theorem colValid74:colValid col74 colDen74 74:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
