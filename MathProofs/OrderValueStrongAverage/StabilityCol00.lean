import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col0:List (Fin 88×ℤ):=[(0,(2)), (2,(2)), (7,(2)), (9,(2)), (15,(2)), (17,(2)), (19,(2)), (22,(2)), (24,(-2)), (25,(2)), (26,(-2)), (27,(2)), (28,(-2)), (29,(2)), (30,(-2)), (31,(2)), (33,(-2)), (34,(-2)), (35,(2)), (36,(-2)), (39,(-2)), (40,(-2)), (41,(2)), (43,(-2)), (44,(-2)), (46,(-2)), (48,(-2)), (50,(-2)), (52,(-2)), (54,(-2)), (55,(-2)), (56,(-2)), (58,(-2)), (60,(-2)), (61,(2)), (62,(-2)), (64,(-2)), (66,(-2)), (68,(-2)), (70,(-2)), (72,(-2)), (74,(-2)), (76,(-2)), (77,(-2)), (78,(-2)), (79,(-2)), (80,(-2)), (81,(-2)), (82,(-2)), (83,(-2)), (87,(1))]
def colDen0:ℕ:=2
theorem colValid0:colValid col0 colDen0 0:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
