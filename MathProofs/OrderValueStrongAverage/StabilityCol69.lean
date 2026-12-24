import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col69:List (Fin 88×ℤ):=[(49,(18758301241680)), (84,(-1923531945)), (85,(-1877291325)), (86,(-1927079037)), (87,(13360613420))]
def colDen69:ℕ:=9379150620840
theorem colValid69:colValid col69 colDen69 69:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
