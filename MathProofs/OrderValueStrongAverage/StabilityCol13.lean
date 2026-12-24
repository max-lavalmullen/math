import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col13:List (Fin 88×ℤ):=[(20,(-29775081336)), (21,(29775081336)), (84,(-13127621)), (85,(-13168221)), (86,(-13168221))]
def colDen13:ℕ:=29775081336
theorem colValid13:colValid col13 colDen13 13:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
