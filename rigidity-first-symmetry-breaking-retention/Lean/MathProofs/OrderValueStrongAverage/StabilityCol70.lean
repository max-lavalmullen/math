import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col70:List (Fin 88×ℤ):=[(51,(18758301241680)), (84,(-1813963173)), (85,(-1773024645)), (86,(-1816859163)), (87,(12406283890))]
def colDen70:ℕ:=9379150620840
theorem colValid70:colValid col70 colDen70 70:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
