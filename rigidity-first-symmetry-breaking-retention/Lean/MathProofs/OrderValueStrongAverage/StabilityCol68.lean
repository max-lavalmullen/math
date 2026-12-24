import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col68:List (Fin 88×ℤ):=[(47,(13895037956800)), (84,(-1513060115)), (85,(-1474104135)), (86,(-1516238855)), (87,(10688490736))]
def colDen68:ℕ:=6947518978400
theorem colValid68:colValid col68 colDen68 68:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
