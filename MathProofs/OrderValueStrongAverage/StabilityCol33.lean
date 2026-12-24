import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col33:List (Fin 88×ℤ):=[(60,(29775081336)), (61,(59550162672)), (84,(-13090443)), (85,(-13127621)), (86,(-13093691))]
def colDen33:ℕ:=29775081336
theorem colValid33:colValid col33 colDen33 33:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
