import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col10:List (Fin 88×ℤ):=[(14,(-29775081336)), (15,(59550162672)), (16,(29775081336)), (84,(-13127621)), (85,(-13168221)), (86,(-13168221))]
def colDen10:ℕ:=29775081336
theorem colValid10:colValid col10 colDen10 10:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
