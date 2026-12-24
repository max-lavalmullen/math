import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col59:List (Fin 88×ℤ):=[(28,(2024705530848)), (29,(4049411061696)), (84,(-810735321)), (85,(-764541527)), (86,(-814568855)), (87,(7443770334))]
def colDen59:ℕ:=2024705530848
theorem colValid59:colValid col59 colDen59 59:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
