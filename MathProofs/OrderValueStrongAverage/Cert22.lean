import MathProofs.OrderValueStrongAverage.Model
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cert22:List (Row 22 × ℚ) := [
  (.mean 0, (14643/72523:ℚ)),
  (.strong 0, (42357/145046:ℚ)),
  (.orderedY 0 1, (24972/72523:ℚ)),
  (.pair 1, (1500/3817:ℚ)),
  (.orderedY 1 2, (2194/46151:ℚ)),
  (.strong 2, (1500/3817:ℚ)),
  (.orderedY 2 3, (10404/362615:ℚ)),
  (.strong 3, (1500/3817:ℚ)),
  (.deficit 4, (1192504/1522983:ℚ)),
  (.pair 4, (2248/1522983:ℚ)),
  (.strong 5, (1500/3817:ℚ)),
  (.orderedY 5 6, (72521/1522983:ℚ)),
  (.strong 6, (1500/3817:ℚ)),
  (.orderedY 6 7, (20354/138453:ℚ)),
  (.strong 7, (1500/3817:ℚ)),
  (.orderedY 7 8, (2276339/7614915:ℚ)),
  (.mean 8, (109160/217569:ℚ)),
  (.strong 8, (30920/217569:ℚ)),
  (.mean 9, (127332/507661:ℚ)),
  (.strong 9, (135834/507661:ℚ)),
  (.mean 10, (278556/942799:ℚ)),
  (.strong 10, (231222/942799:ℚ)),
  (.pair 11, (2220846/6599593:ℚ)),
  (.strong 11, (372654/6599593:ℚ)),
  (.mean 12, (949338/2538305:ℚ)),
  (.strong 12, (522831/2538305:ℚ)),
  (.pair 13, (1500/3817:ℚ)),
  (.orderedY 13 14, (114881/7614915:ℚ)),
  (.mean 14, (19589714/43151185:ℚ)),
  (.strong 14, (7162643/43151185:ℚ)),
  (.mean 15, (18431951/48082749:ℚ)),
  (.pair 15, (50026/599963:ℚ)),
  (.strong 15, (79384171/673158486:ℚ)),
  (.mean 16, (15842/80157:ℚ)),
  (.pair 16, (23579/80157:ℚ)),
  (.mean 17, (264124/1087845:ℚ)),
  (.pair 17, (26858/98895:ℚ)),
  (.mean 18, (719484/2538305:ℚ)),
  (.pair 18, (57978/230755:ℚ)),
  (.mean 19, (8552/26719:ℚ)),
  (.pair 19, (6224/26719:ℚ)),
  (.mean 20, (216992/614537:ℚ)),
  (.pair 20, (133004/614537:ℚ)),
  (.mean 21, (33618/87791:ℚ)),
  (.pair 21, (17691/87791:ℚ)),
  (.gapY 0, (1:ℚ)),
  (.gapY 1, (1:ℚ)),
  (.gapY 2, (1:ℚ)),
  (.gapY 3, (1:ℚ)),
  (.gapX 4, (101/347:ℚ)),
  (.gapY 4, (246/347:ℚ)),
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
  (.gapX 21, (1:ℚ))]

theorem cert22_valid:validCertificate cert22:=by
  apply cert_valid_of_all
  decide +kernel

theorem cert22_eq:∀ k,certVector cert22 k=target (100/7981:ℚ) k:=by
  intro k
  rw [←certVectorFast_eq,←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_22_sorted {F:ℝ→ℝ}{c:Fin 22→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 22)),(c i:ℝ)≤B)
    (act:∀ i:Fin 22, B≤F (c i))(sorted:Antitone c):
    7881*M.RB univ≤7981*M.HB univ:=by
  have H:=strong_sorted_bound (by decide : 0<22) (100/7981:ℚ) cert22 cert22_valid cert22_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms cert22_valid
#print axioms cert22_eq
#print axioms strong_active_22_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
