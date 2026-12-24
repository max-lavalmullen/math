import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col61:List (Fin 88×ℤ):=[(32,(625276708056)), (33,(625276708056)), (84,(-216323443)), (85,(-206152352)), (86,(-217213232)), (87,(1828294468))]
def colDen61:ℕ:=625276708056
theorem colValid61:colValid col61 colDen61 61:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
