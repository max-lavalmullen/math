import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col34:List (Fin 88×ℤ):=[(62,(29775081336)), (63,(89325244008)), (84,(-13090443)), (85,(-13127621)), (86,(-13093691))]
def colDen34:ℕ:=29775081336
theorem colValid34:colValid col34 colDen34 34:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
