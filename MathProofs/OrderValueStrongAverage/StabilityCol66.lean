import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col66:List (Fin 88×ℤ):=[(42,(10272403060920)), (43,(10272403060920)), (84,(-2533947858)), (85,(-2457936515)), (86,(-2540639915)), (87,(18609425835))]
def colDen66:ℕ:=10272403060920
theorem colValid66:colValid col66 colDen66 66:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
