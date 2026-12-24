import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col71:List (Fin 88×ℤ):=[(53,(103617283049280)), (84,(-9462356437)), (85,(-9260772130)), (86,(-9475209730)), (87,(63803745720))]
def colDen71:ℕ:=51808641524640
theorem colValid71:colValid col71 colDen71 71:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
