import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col43:List (Fin 88×ℤ):=[(80,(29775081336)), (81,(59550162672)), (84,(-13090443)), (85,(-13127621)), (86,(-13093691))]
def colDen43:ℕ:=29775081336
theorem colValid43:colValid col43 colDen43 43:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
