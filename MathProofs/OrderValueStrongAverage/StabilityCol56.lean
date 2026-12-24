import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col56:List (Fin 88×ℤ):=[(22,(119100325344)), (23,(-59550162672)), (84,(-27752699)), (85,(-27752699)), (86,(-30195659)), (87,(327198696))]
def colDen56:ℕ:=59550162672
theorem colValid56:colValid col56 colDen56 56:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
