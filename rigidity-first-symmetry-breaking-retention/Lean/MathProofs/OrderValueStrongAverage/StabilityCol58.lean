import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col58:List (Fin 88×ℤ):=[(26,(893252440080)), (27,(1786504880160)), (84,(-385676952)), (85,(-361490872)), (86,(-387619312)), (87,(3721885167))]
def colDen58:ℕ:=893252440080
theorem colValid58:colValid col58 colDen58 58:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
