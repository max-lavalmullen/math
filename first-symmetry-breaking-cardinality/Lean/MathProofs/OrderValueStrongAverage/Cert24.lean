import MathProofs.OrderValueStrongAverage.Model
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cert24:List (Row 24 × ℚ) := [
  (.deficit 0, (3575/4512:ℚ)),
  (.orderedY 0 1, (115/188:ℚ)),
  (.pair 1, (3575/9024:ℚ)),
  (.orderedY 1 2, (66215/207552:ℚ)),
  (.strong 2, (3575/9024:ℚ)),
  (.orderedY 2 3, (649243/2283072:ℚ)),
  (.strong 3, (3575/9024:ℚ)),
  (.orderedY 3 4, (1218505/5327168:ℚ)),
  (.pair 4, (3155765/15981504:ℚ)),
  (.strong 4, (132315/665896:ℚ)),
  (.deficit 5, (2047125/2663584:ℚ)),
  (.pair 5, (94975/7990752:ℚ)),
  (.pair 6, (67925/1089648:ℚ)),
  (.strong 6, (1455025/4358592:ℚ)),
  (.old 7, (196235/1712304:ℚ)),
  (.strong 7, (512005/2283072:ℚ)),
  (.mean 8, (2015/12144:ℚ)),
  (.strong 8, (238355/761024:ℚ)),
  (.mean 9, (40885/190256:ℚ)),
  (.strong 9, (659165/2283072:ℚ)),
  (.mean 10, (63155/242144:ℚ)),
  (.strong 10, (193055/726432:ℚ)),
  (.mean 11, (10495/34592:ℚ)),
  (.strong 11, (12685/51888:ℚ)),
  (.mean 12, (248849/726432:ℚ)),
  (.strong 12, (163363/726432:ℚ)),
  (.mean 13, (377957/998844:ℚ)),
  (.strong 13, (3307669/15981504:ℚ)),
  (.mean 14, (7976615/19406112:ℚ)),
  (.strong 14, (1849865/9703056:ℚ)),
  (.mean 15, (801745/1819323:ℚ)),
  (.strong 15, (20472385/116436672:ℚ)),
  (.mean 16, (7605635/16266888:ℚ)),
  (.strong 16, (21132535/130135104:ℚ)),
  (.mean 17, (18481993/56934108:ℚ)),
  (.pair 17, (71597/428076:ℚ)),
  (.strong 17, (60671165/910945728:ℚ)),
  (.mean 18, (1881133/7990752:ℚ)),
  (.pair 18, (278137/998844:ℚ)),
  (.mean 19, (95615/347424:ℚ)),
  (.pair 19, (44915/173712:ℚ)),
  (.mean 20, (2486965/7990752:ℚ)),
  (.pair 20, (480545/1997688:ℚ)),
  (.mean 21, (11895/34592:ℚ)),
  (.pair 21, (11635/51888:ℚ)),
  (.mean 22, (64597/172960:ℚ)),
  (.pair 22, (108667/518880:ℚ)),
  (.mean 23, (3011/7520:ℚ)),
  (.pair 23, (4421/22560:ℚ)),
  (.gapY 0, (1:ℚ)),
  (.gapY 1, (1:ℚ)),
  (.gapY 2, (1:ℚ)),
  (.gapY 3, (1:ℚ)),
  (.gapX 4, (3/188:ℚ)),
  (.gapY 4, (185/188:ℚ)),
  (.gapX 5, (1:ℚ)),
  (.gapX 6, (1:ℚ)),
  (.gapX 7, (1:ℚ)),
  (.gapX 8, (1:ℚ)),
  (.gapX 9, (1:ℚ)),
  (.gapX 10, (1:ℚ)),
  (.gapX 11, (1:ℚ)),
  (.gapX 12, (1:ℚ)),
  (.gapX 13, (1:ℚ)),
  (.gapX 14, (1:ℚ)),
  (.gapX 15, (1:ℚ)),
  (.gapX 16, (1:ℚ)),
  (.gapX 17, (1:ℚ)),
  (.gapX 18, (1:ℚ)),
  (.gapX 19, (1:ℚ)),
  (.gapX 20, (1:ℚ)),
  (.gapX 21, (1:ℚ)),
  (.gapX 22, (1:ℚ)),
  (.gapX 23, (1:ℚ))]

theorem cert24_valid:validCertificate cert24:=by
  apply cert_valid_of_all
  decide +kernel

theorem cert24_eq:∀ k,certVector cert24 k=target (11/940:ℚ) k:=by
  intro k
  rw [←certVectorFast_eq,←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_24_sorted {F:ℝ→ℝ}{c:Fin 24→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 24)),(c i:ℝ)≤B)
    (act:∀ i:Fin 24, B≤F (c i))(sorted:Antitone c):
    929*M.RB univ≤940*M.HB univ:=by
  have H:=strong_sorted_bound (by decide : 0<24) (11/940:ℚ) cert24 cert24_valid cert24_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms cert24_valid
#print axioms cert24_eq
#print axioms strong_active_24_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
