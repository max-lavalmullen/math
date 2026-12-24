import MathProofs.OrderValueStrongAverage.Model
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cert20:List (Row 20 × ℚ) := [
  (.deficit 0, (165/212:ℚ)),
  (.orderedY 0 1, (26/53:ℚ)),
  (.pair 1, (458155/1917328:ℚ)),
  (.strong 1, (287975/1917328:ℚ)),
  (.orderedY 1 2, (35111/100912:ℚ)),
  (.strong 2, (165/424:ℚ)),
  (.orderedY 2 3, (3358869/9586640:ℚ)),
  (.strong 3, (165/424:ℚ)),
  (.orderedY 3 4, (2027311/5751984:ℚ)),
  (.pair 4, (165/424:ℚ)),
  (.pair 5, (162437/1917328:ℚ)),
  (.strong 5, (583693/1917328:ℚ)),
  (.deficit 6, (207251/410856:ℚ)),
  (.pair 6, (2123/15504:ℚ)),
  (.strong 7, (142417/483360:ℚ)),
  (.orderedX 7 8, (45683/241680:ℚ)),
  (.mean 8, (351629/821712:ℚ)),
  (.strong 8, (369361/1369520:ℚ)),
  (.deficit 9, (7093/34238:ℚ)),
  (.pair 9, (39109/136952:ℚ)),
  (.mean 10, (585041/1780376:ℚ)),
  (.strong 10, (800629/3560752:ℚ)),
  (.mean 11, (4585151/12462632:ℚ)),
  (.strong 11, (5114539/24925264:ℚ)),
  (.mean 12, (11606477/28759920:ℚ)),
  (.strong 12, (10777423/57519840:ℚ)),
  (.mean 13, (1790269/4108560:ℚ)),
  (.strong 13, (1407431/8217120:ℚ)),
  (.mean 14, (127277/273904:ℚ)),
  (.strong 14, (85903/547808:ℚ)),
  (.mean 15, (7073/14416:ℚ)),
  (.strong 15, (4147/28832:ℚ)),
  (.mean 16, (35189/68476:ℚ)),
  (.strong 16, (9053/68476:ℚ)),
  (.mean 17, (5863/20140:ℚ)),
  (.pair 17, (2453/10070:ℚ)),
  (.mean 18, (46299/140980:ℚ)),
  (.pair 18, (31713/140980:ℚ)),
  (.mean 19, (3167315/5751984:ℚ)),
  (.pair 19, (111781/5751984:ℚ)),
  (.strong 19, (155129/1643424:ℚ)),
  (.gapY 0, (1:ℚ)),
  (.gapY 1, (1:ℚ)),
  (.gapY 2, (1:ℚ)),
  (.gapY 3, (1:ℚ)),
  (.gapX 4, (30/53:ℚ)),
  (.gapY 4, (23/53:ℚ)),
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
  (.gapX 19, (1:ℚ))]

theorem cert20_valid:validCertificate cert20:=by
  apply cert_valid_of_all
  decide +kernel

theorem cert20_eq:∀ k,certVector cert20 k=target (5/371:ℚ) k:=by
  intro k
  rw [←certVectorFast_eq,←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_20_sorted {F:ℝ→ℝ}{c:Fin 20→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 20)),(c i:ℝ)≤B)
    (act:∀ i:Fin 20, B≤F (c i))(sorted:Antitone c):
    366*M.RB univ≤371*M.HB univ:=by
  have H:=strong_sorted_bound (by decide : 0<20) (5/371:ℚ) cert20 cert20_valid cert20_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms cert20_valid
#print axioms cert20_eq
#print axioms strong_active_20_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
