import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col80:List (Fin 88×ℤ):=[(71,(3573009760320)), (84,(-206041739)), (85,(-202855280)), (86,(-205962224)), (87,(1270629360))]
def colDen80:ℕ:=1786504880160
theorem colValid80:colValid col80 colDen80 80:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
