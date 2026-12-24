import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col52:List (Fin 88×ℤ):=[(15,(255214982880)), (84,(-79450159)), (85,(-78556959)), (86,(-78556959)), (87,(1417861016))]
def colDen52:ℕ:=127607491440
theorem colValid52:colValid col52 colDen52 52:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
