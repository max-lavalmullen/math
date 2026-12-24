import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col46:List (Fin 88×ℤ):=[(1,(2126791524)), (2,(4253583048)), (3,(-2126791524)), (84,(-2063908)), (85,(-1998948)), (86,(-1998948)), (87,(177232627))]
def colDen46:ℕ:=2126791524
theorem colValid46:colValid col46 colDen46 46:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
