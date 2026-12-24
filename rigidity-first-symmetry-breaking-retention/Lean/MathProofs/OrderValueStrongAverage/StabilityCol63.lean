import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col63:List (Fin 88×ℤ):=[(36,(12505534161120)), (37,(25011068322240)), (84,(-3761337075)), (85,(-3614800588)), (86,(-3774532076)), (87,(29775081336))]
def colDen63:ℕ:=12505534161120
theorem colValid63:colValid col63 colDen63 63:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
