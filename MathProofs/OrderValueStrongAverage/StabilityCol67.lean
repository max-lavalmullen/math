import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col67:List (Fin 88×ℤ):=[(45,(2552149828800)), (84,(-295547985)), (85,(-287354965)), (86,(-296247445)), (87,(2126791524))]
def colDen67:ℕ:=1276074914400
theorem colValid67:colValid col67 colDen67 67:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
