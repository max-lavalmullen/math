import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col51:List (Fin 88×ℤ):=[(13,(178650488016)), (84,(-119728577)), (85,(-118137057)), (86,(-118137057)), (87,(2481256778))]
def colDen51:ℕ:=178650488016
theorem colValid51:colValid col51 colDen51 51:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
