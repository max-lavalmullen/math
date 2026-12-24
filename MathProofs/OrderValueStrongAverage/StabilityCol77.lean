import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col77:List (Fin 88×ℤ):=[(65,(35432346789840)), (84,(-2357313789)), (85,(-2318022182)), (86,(-2357600630)), (87,(14887540668))]
def colDen77:ℕ:=17716173394920
theorem colValid77:colValid col77 colDen77 77:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
