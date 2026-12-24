import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col60:List (Fin 88×ℤ):=[(30,(6074116592544)), (31,(12148233185088)), (84,(-2259039713)), (85,(-2142132447)), (86,(-2269025343)), (87,(19850054224))]
def colDen60:ℕ:=6074116592544
theorem colValid60:colValid col60 colDen60 60:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
