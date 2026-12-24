import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col55:List (Fin 88×ℤ):=[(21,(8507166096)), (84,(-4258523)), (85,(-4226043)), (86,(-4226043)), (87,(54533116))]
def colDen55:ℕ:=8507166096
theorem colValid55:colValid col55 colDen55 55:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
