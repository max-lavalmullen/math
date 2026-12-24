import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col7:List (Fin 88×ℤ):=[(9,(59550162672)), (84,(-13127621)), (85,(-13168221)), (86,(-13168221))]
def colDen7:ℕ:=29775081336
theorem colValid7:colValid col7 colDen7 7:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
