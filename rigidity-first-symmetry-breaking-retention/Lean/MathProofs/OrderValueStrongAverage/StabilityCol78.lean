import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col78:List (Fin 88×ℤ):=[(67,(893252440080)), (84,(-56602967)), (85,(-55685226)), (86,(-56599860)), (87,(354465254))]
def colDen78:ℕ:=446626220040
theorem colValid78:colValid col78 colDen78 78:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
