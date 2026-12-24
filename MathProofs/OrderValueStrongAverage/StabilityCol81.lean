import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col81:List (Fin 88×ℤ):=[(73,(893252440080)), (84,(-49212009)), (85,(-48466180)), (86,(-49185380)), (87,(301367220))]
def colDen81:ℕ:=446626220040
theorem colValid81:colValid col81 colDen81 81:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
