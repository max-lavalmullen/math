import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col62:List (Fin 88×ℤ):=[(34,(3126383540280)), (35,(6252767080560)), (84,(-1007717405)), (85,(-964626068)), (86,(-1011555506)), (87,(8227325106))]
def colDen62:ℕ:=3126383540280
theorem colValid62:colValid col62 colDen62 62:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
