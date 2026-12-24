import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col65:List (Fin 88×ℤ):=[(40,(10272403060920)), (41,(20544806121840)), (84,(-2702908687)), (85,(-2614775010)), (86,(-2710809762)), (87,(20301191820))]
def colDen65:ℕ:=10272403060920
theorem colValid65:colValid col65 colDen65 65:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
