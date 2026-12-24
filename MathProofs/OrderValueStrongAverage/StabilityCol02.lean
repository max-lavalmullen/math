import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col2:List (Fin 88×ℤ):=[(0,(-1)), (2,(-1)), (4,(-1)), (6,(-1)), (7,(-1)), (9,(-1)), (11,(-1)), (13,(-1)), (15,(-1)), (17,(-1)), (19,(-1)), (21,(-1)), (22,(-1)), (25,(-1)), (27,(-1)), (29,(-1)), (31,(-1)), (32,(-1)), (35,(-1)), (38,(-1)), (41,(-1)), (42,(-1)), (44,(1)), (46,(1)), (48,(1)), (50,(1)), (52,(1)), (54,(1)), (56,(1)), (58,(1)), (60,(1)), (61,(-1)), (62,(1)), (64,(1)), (66,(1)), (68,(1)), (70,(1)), (72,(1)), (74,(1)), (76,(1)), (78,(1)), (80,(1)), (82,(1))]
def colDen2:ℕ:=1
theorem colValid2:colValid col2 colDen2 2:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
