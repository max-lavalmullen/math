import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col82:List (Fin 88×ℤ):=[(75,(6252767080560)), (84,(-329424718)), (85,(-324522653)), (86,(-329197453)), (87,(2004092013))]
def colDen82:ℕ:=3126383540280
theorem colValid82:colValid col82 colDen82 82:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
