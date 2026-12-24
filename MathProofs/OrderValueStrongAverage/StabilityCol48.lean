import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col48:List (Fin 88×ℤ):=[(5,(127607491440)), (6,(127607491440)), (7,(255214982880)), (8,(-127607491440)), (84,(-106790675)), (85,(-104370915)), (86,(-104370915)), (87,(4253583048))]
def colDen48:ℕ:=127607491440
theorem colValid48:colValid col48 colDen48 48:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
