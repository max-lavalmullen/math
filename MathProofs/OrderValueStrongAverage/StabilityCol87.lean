import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col87:List (Fin 88×ℤ):=[(84,(1)), (85,(1)), (86,(1))]
def colDen87:ℕ:=1
theorem colValid87:colValid col87 colDen87 87:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
