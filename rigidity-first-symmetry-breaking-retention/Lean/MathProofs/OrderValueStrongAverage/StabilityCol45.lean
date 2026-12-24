import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col45:List (Fin 88×ℤ):=[(0,(2126791524)), (1,(-1063395762)), (84,(-1110941)), (85,(-1070341)), (86,(-1070341)), (87,(177232627))]
def colDen45:ℕ:=1063395762
theorem colValid45:colValid col45 colDen45 45:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
