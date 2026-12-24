import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col18:List (Fin 88×ℤ):=[(30,(59550162672)), (31,(59550162672)), (84,(-13090443)), (85,(-13127621)), (86,(-13093691))]
def colDen18:ℕ:=29775081336
theorem colValid18:colValid col18 colDen18 18:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
