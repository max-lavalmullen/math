import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col29:List (Fin 88×ℤ):=[(52,(29775081336)), (53,(89325244008)), (84,(-13090443)), (85,(-13127621)), (86,(-13093691))]
def colDen29:ℕ:=29775081336
theorem colValid29:colValid col29 colDen29 29:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
