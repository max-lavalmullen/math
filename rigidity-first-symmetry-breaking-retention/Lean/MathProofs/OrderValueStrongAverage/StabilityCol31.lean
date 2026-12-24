import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col31:List (Fin 88×ℤ):=[(56,(29775081336)), (57,(89325244008)), (84,(-13090443)), (85,(-13127621)), (86,(-13093691))]
def colDen31:ℕ:=29775081336
theorem colValid31:colValid col31 colDen31 31:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
