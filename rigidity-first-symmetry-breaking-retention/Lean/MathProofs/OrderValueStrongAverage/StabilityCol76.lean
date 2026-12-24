import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col76:List (Fin 88×ℤ):=[(63,(425188161478080)), (84,(-29732232603)), (85,(-29221175305)), (86,(-29741334505)), (87,(189477790320))]
def colDen76:ℕ:=212594080739040
theorem colValid76:colValid col76 colDen76 76:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
