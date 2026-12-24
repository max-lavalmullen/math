import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col72:List (Fin 88×ℤ):=[(55,(51808641524640)), (84,(-8947816107)), (85,(-8766914774)), (86,(-8957924086)), (87,(59550162672))]
def colDen72:ℕ:=51808641524640
theorem colValid72:colValid col72 colDen72 72:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
