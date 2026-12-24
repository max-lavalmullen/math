import MathProofs.OrderValueStrongAverage.Model
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cert23:List (Row 23 × ℚ) := [
  (.mean 0, (9610/16629:ℚ)),
  (.strong 0, (3515/33258:ℚ)),
  (.mean 1, (332743/24328227:ℚ)),
  (.strong 1, (9434566/24328227:ℚ)),
  (.orderedY 1 2, (60161/705166:ℚ)),
  (.deficit 2, (57551929/97312908:ℚ)),
  (.strong 2, (19255571/194625816:ℚ)),
  (.orderedY 2 3, (469580/8109409:ℚ)),
  (.deficit 3, (4375/5543:ℚ)),
  (.orderedY 3 4, (370960/24328227:ℚ)),
  (.strong 4, (4375/11086:ℚ)),
  (.old 5, (3785/128212:ℚ)),
  (.strong 5, (2066335/5897752:ℚ)),
  (.deficit 6, (13091605/20852766:ℚ)),
  (.pair 6, (3367145/41705532:ℚ)),
  (.deficit 7, (21547/41211:ℚ)),
  (.pair 7, (126272/947853:ℚ)),
  (.mean 8, (213610/1158487:ℚ)),
  (.strong 8, (700765/2316974:ℚ)),
  (.mean 9, (11334145/48656454:ℚ)),
  (.strong 9, (27069605/97312908:ℚ)),
  (.mean 10, (176013065/632533902:ℚ)),
  (.strong 10, (323235685/1265067804:ℚ)),
  (.mean 11, (3067980/9583847:ℚ)),
  (.strong 11, (4496395/19167694:ℚ)),
  (.mean 12, (8721148/24328227:ℚ)),
  (.strong 12, (10480727/48656454:ℚ)),
  (.mean 13, (994475/2527608:ℚ)),
  (.strong 13, (1000525/5055216:ℚ)),
  (.mean 14, (66991205/157554232:ℚ)),
  (.strong 14, (57363795/315108464:ℚ)),
  (.mean 15, (80460560/177248511:ℚ)),
  (.strong 15, (59438815/354497022:ℚ)),
  (.mean 16, (3184270/6634971:ℚ)),
  (.strong 16, (2052605/13269942:ℚ)),
  (.mean 17, (8164157/16218818:ℚ)),
  (.strong 17, (4637093/32437636:ℚ)),
  (.mean 18, (2320205/4423314:ℚ)),
  (.strong 18, (50915/384636:ℚ)),
  (.mean 19, (381575/1280433:ℚ)),
  (.pair 19, (13675/55671:ℚ)),
  (.mean 20, (20275/60973:ℚ)),
  (.pair 20, (13925/60973:ℚ)),
  (.mean 21, (133075/365838:ℚ)),
  (.pair 21, (155675/731676:ℚ)),
  (.mean 22, (13039/33258:ℚ)),
  (.pair 22, (13211/66516:ℚ)),
  (.gapY 0, (1:ℚ)),
  (.gapY 1, (1:ℚ)),
  (.gapY 2, (1:ℚ)),
  (.gapY 3, (1:ℚ)),
  (.gapX 4, (37/241:ℚ)),
  (.gapY 4, (204/241:ℚ)),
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
  (.gapX 22, (1:ℚ))]

theorem cert23_valid:validCertificate cert23:=by
  apply cert_valid_of_all
  decide +kernel

theorem cert23_eq:∀ k,certVector cert23 k=target (35/2892:ℚ) k:=by
  intro k
  rw [←certVectorFast_eq,←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_23_sorted {F:ℝ→ℝ}{c:Fin 23→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 23)),(c i:ℝ)≤B)
    (act:∀ i:Fin 23, B≤F (c i))(sorted:Antitone c):
    2857*M.RB univ≤2892*M.HB univ:=by
  have H:=strong_sorted_bound (by decide : 0<23) (35/2892:ℚ) cert23 cert23_valid cert23_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms cert23_valid
#print axioms cert23_eq
#print axioms strong_active_23_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
