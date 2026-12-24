import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col49:List (Fin 88×ℤ):=[(8,(446626220040)), (9,(893252440080)), (10,(-446626220040)), (84,(-347059021)), (85,(-340465581)), (86,(-340465581)), (87,(10633957620))]
def colDen49:ℕ:=446626220040
theorem colValid49:colValid col49 colDen49 49:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
