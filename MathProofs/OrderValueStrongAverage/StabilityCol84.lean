import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col84:List (Fin 88×ℤ):=[(79,(2501106832224)), (84,(-241654683)), (85,(-238170611)), (86,(-241420403)), (87,(1452442992))]
def colDen84:ℕ:=2501106832224
theorem colValid84:colValid col84 colDen84 84:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
