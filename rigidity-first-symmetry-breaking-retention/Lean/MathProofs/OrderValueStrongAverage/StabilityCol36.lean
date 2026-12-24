import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col36:List (Fin 88×ℤ):=[(66,(29775081336)), (67,(89325244008)), (84,(-13090443)), (85,(-13127621)), (86,(-13093691))]
def colDen36:ℕ:=29775081336
theorem colValid36:colValid col36 colDen36 36:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
