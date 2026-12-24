import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col38:List (Fin 88×ℤ):=[(70,(29775081336)), (71,(89325244008)), (84,(-13090443)), (85,(-13127621)), (86,(-13093691))]
def colDen38:ℕ:=29775081336
theorem colValid38:colValid col38 colDen38 38:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
