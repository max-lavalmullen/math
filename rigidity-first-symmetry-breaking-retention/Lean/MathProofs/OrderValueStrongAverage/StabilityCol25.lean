import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col25:List (Fin 88×ℤ):=[(44,(29775081336)), (45,(89325244008)), (84,(-13090443)), (85,(-13127621)), (86,(-13093691))]
def colDen25:ℕ:=29775081336
theorem colValid25:colValid col25 colDen25 25:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
