import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col8:List (Fin 88×ℤ):=[(11,(29775081336)), (12,(29775081336)), (84,(-13127621)), (85,(-13168221)), (86,(-13168221))]
def colDen8:ℕ:=29775081336
theorem colValid8:colValid col8 colDen8 8:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
