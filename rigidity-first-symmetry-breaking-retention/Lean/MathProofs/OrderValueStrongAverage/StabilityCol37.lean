import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col37:List (Fin 88×ℤ):=[(68,(29775081336)), (69,(89325244008)), (84,(-13090443)), (85,(-13127621)), (86,(-13093691))]
def colDen37:ℕ:=29775081336
theorem colValid37:colValid col37 colDen37 37:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
