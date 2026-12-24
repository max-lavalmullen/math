import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col54:List (Fin 88×ℤ):=[(19,(21267915240)), (84,(-5721508)), (85,(-5672788)), (86,(-5672788)), (87,(80560285))]
def colDen54:ℕ:=10633957620
theorem colValid54:colValid col54 colDen54 54:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
