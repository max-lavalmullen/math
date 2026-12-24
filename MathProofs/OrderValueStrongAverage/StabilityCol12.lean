import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col12:List (Fin 88×ℤ):=[(18,(-29775081336)), (19,(59550162672)), (20,(29775081336)), (84,(-13127621)), (85,(-13168221)), (86,(-13168221))]
def colDen12:ℕ:=29775081336
theorem colValid12:colValid col12 colDen12 12:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
