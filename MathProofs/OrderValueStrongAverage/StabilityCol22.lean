import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col22:List (Fin 88×ℤ):=[(38,(29775081336)), (39,(59550162672)), (84,(-13090443)), (85,(-13127621)), (86,(-13093691))]
def colDen22:ℕ:=29775081336
theorem colValid22:colValid col22 colDen22 22:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
