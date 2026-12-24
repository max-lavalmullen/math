import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col83:List (Fin 88×ℤ):=[(77,(12505534161120)), (84,(-1261245413)), (85,(-1242785733)), (86,(-1260195333)), (87,(7625325708))]
def colDen83:ℕ:=12505534161120
theorem colValid83:colValid col83 colDen83 83:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
