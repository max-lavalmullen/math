import MathProofs.OrderValueStrongAverage.Model
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cert28:List (Row 28 × ℚ) := [
  (.mean 0, (349903/19176066:ℚ)),
  (.strong 0, (30179419/76704264:ℚ)),
  (.orderedY 0 1, (13384961/19176066:ℚ)),
  (.old 1, (3825/14252:ℚ)),
  (.orderedY 1 2, (2255075/4261348:ℚ)),
  (.old 2, (1506207/8522696:ℚ)),
  (.orderedX 2 3, (2343429/8522696:ℚ)),
  (.strong 3, (136957/297765:ℚ)),
  (.orderedX 3 4, (61445323/383521320:ℚ)),
  (.deficit 4, (5016019/5558280:ℚ)),
  (.orderedX 4 5, (1723733/27394380:ℚ)),
  (.strong 5, (36722349/85226960:ℚ)),
  (.orderedX 5 6, (2423371/383521320:ℚ)),
  (.strong 6, (311215621/767042640:ℚ)),
  (.strong 7, (11475/28504:ℚ)),
  (.orderedY 7 8, (18046459/383521320:ℚ)),
  (.pair 8, (621314831/4218734520:ℚ)),
  (.strong 8, (134630318/527341815:ℚ)),
  (.deficit 9, (20996829341/80155955880:ℚ)),
  (.old 9, (8192641/54086340:ℚ)),
  (.strong 9, (309403001/6970083120:ℚ)),
  (.old 10, (19171097/95880330:ℚ)),
  (.strong 10, (13123181/127840440:ℚ)),
  (.deficit 11, (1704247/3043820:ℚ)),
  (.mean 11, (1306349/5326685:ℚ)),
  (.deficit 12, (198631157/383521320:ℚ)),
  (.mean 12, (15737299/54788760:ℚ)),
  (.deficit 13, (753601/4916940:ℚ)),
  (.pair 13, (1602637/4916940:ℚ)),
  (.deficit 14, (134709/1638980:ℚ)),
  (.pair 14, (296229/819490:ℚ)),
  (.mean 15, (48182867/255680880:ℚ)),
  (.old 15, (22525519/109577520:ℚ)),
  (.mean 16, (154269013/3643452540:ℚ)),
  (.pair 16, (198518383/520493220:ℚ)),
  (.mean 17, (221632743/809656120:ℚ)),
  (.old 17, (20488667/115665160:ℚ)),
  (.deficit 18, (1053211/3196011:ℚ)),
  (.mean 18, (6080231/12784044:ℚ)),
  (.mean 19, (121170017/351561210:ℚ)),
  (.old 19, (323779091/2109367260:ℚ)),
  (.mean 20, (352024377/937496560:ℚ)),
  (.old 20, (134267041/937496560:ℚ)),
  (.mean 21, (103195951/255680880:ℚ)),
  (.old 21, (14666507/109577520:ℚ)),
  (.mean 22, (124556/409745:ℚ)),
  (.pair 22, (117343/468280:ℚ)),
  (.deficit 23, (62187/264680:ℚ)),
  (.mean 23, (1056441/1852760:ℚ)),
  (.mean 24, (131779/277914:ℚ)),
  (.old 24, (26281/238212:ℚ)),
  (.mean 25, (68620/138957:ℚ)),
  (.old 25, (173045/1667484:ℚ)),
  (.mean 26, (423105/826616:ℚ)),
  (.old 26, (11545/118088:ℚ)),
  (.mean 27, (436803/826616:ℚ)),
  (.old 27, (76249/826616:ℚ)),
  (.gapY 0, (1:ℚ)),
  (.gapY 1, (1:ℚ)),
  (.gapY 2, (1:ℚ)),
  (.gapY 3, (1:ℚ)),
  (.gapY 4, (1:ℚ)),
  (.gapX 5, (277/509:ℚ)),
  (.gapY 5, (232/509:ℚ)),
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
  (.gapX 23, (1:ℚ)),
  (.gapX 24, (1:ℚ)),
  (.gapX 25, (1:ℚ)),
  (.gapX 26, (1:ℚ)),
  (.gapX 27, (1:ℚ))]

theorem cert28_valid:validCertificate cert28:=by
  apply cert_valid_of_all
  decide +kernel

theorem cert28_eq:∀ k,certVector cert28 k=target (153/14761:ℚ) k:=by
  intro k
  rw [←certVectorFast_eq,←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_28_sorted {F:ℝ→ℝ}{c:Fin 28→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 28)),(c i:ℝ)≤B)
    (act:∀ i:Fin 28, B≤F (c i))(sorted:Antitone c):
    14608*M.RB univ≤14761*M.HB univ:=by
  have H:=strong_sorted_bound (by decide : 0<28) (153/14761:ℚ) cert28 cert28_valid cert28_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms cert28_valid
#print axioms cert28_eq
#print axioms strong_active_28_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
