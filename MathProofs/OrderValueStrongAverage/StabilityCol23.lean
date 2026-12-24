import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col23:List (Fin 88×ℤ):=[(40,(59550162672)), (41,(59550162672)), (84,(-13090443)), (85,(-13127621)), (86,(-13093691))]
def colDen23:ℕ:=29775081336
theorem colValid23:colValid col23 colDen23 23:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
