import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col30:List (Fin 88×ℤ):=[(54,(29775081336)), (55,(59550162672)), (84,(-13090443)), (85,(-13127621)), (86,(-13093691))]
def colDen30:ℕ:=29775081336
theorem colValid30:colValid col30 colDen30 30:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
