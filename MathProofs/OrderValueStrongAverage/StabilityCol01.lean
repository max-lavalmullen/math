import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col1:List (Fin 88×ℤ):=[(0,(-2)), (2,(-2)), (7,(-2)), (9,(-2)), (15,(-2)), (17,(-2)), (19,(-2)), (22,(-2)), (25,(-2)), (27,(-2)), (29,(-2)), (31,(-2)), (35,(-2)), (37,(-2)), (41,(-2)), (45,(-2)), (47,(-2)), (49,(-2)), (51,(-2)), (53,(-2)), (57,(-2)), (59,(-2)), (61,(-2)), (63,(-2)), (65,(-2)), (67,(-2)), (69,(-2)), (71,(-2)), (73,(-2)), (75,(-2)), (87,(1))]
def colDen1:ℕ:=2
theorem colValid1:colValid col1 colDen1 1:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
