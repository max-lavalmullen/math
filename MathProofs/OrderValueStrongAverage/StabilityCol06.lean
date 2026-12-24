import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col6:List (Fin 88×ℤ):=[(6,(29775081336)), (7,(59550162672)), (84,(-13127621)), (85,(-13168221)), (86,(-13168221))]
def colDen6:ℕ:=29775081336
theorem colValid6:colValid col6 colDen6 6:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
