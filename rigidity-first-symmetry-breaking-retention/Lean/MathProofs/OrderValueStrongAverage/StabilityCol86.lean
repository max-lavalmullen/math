import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col86:List (Fin 88×ℤ):=[(83,(29775081336)), (84,(-2646915)), (85,(-2609737)), (86,(-2643667)), (87,(15737358))]
def colDen86:ℕ:=29775081336
theorem colValid86:colValid col86 colDen86 86:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
