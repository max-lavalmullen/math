import MathProofs.OrderValueStrongAverage.Model
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cert26:List (Row 26 × ℚ) := [
  (.strong 0, (987/2470:ℚ)),
  (.orderedY 0 1, (4074/6175:ℚ)),
  (.deficit 1, (425748/1562275:ℚ)),
  (.mean 1, (822807/1562275:ℚ)),
  (.orderedY 1 2, (361992/1562275:ℚ)),
  (.strong 2, (987/2470:ℚ)),
  (.orderedY 2 3, (5428107/31245500:ℚ)),
  (.strong 3, (987/2470:ℚ)),
  (.orderedY 3 4, (682603/7811375:ℚ)),
  (.strong 4, (987/2470:ℚ)),
  (.orderedY 4 5, (35193/1562275:ℚ)),
  (.strong 5, (987/2470:ℚ)),
  (.pair 6, (40567/1442100:ℚ)),
  (.strong 6, (6963959/18747300:ℚ)),
  (.deficit 7, (29850317/46868250:ℚ)),
  (.pair 7, (7606333/93736500:ℚ)),
  (.mean 8, (1042944/7811375:ℚ)),
  (.strong 8, (399987/1201750:ℚ)),
  (.mean 9, (130452/710125:ℚ)),
  (.strong 9, (33621/109250:ℚ)),
  (.mean 10, (75957/328900:ℚ)),
  (.strong 10, (3551037/12498200:ℚ)),
  (.mean 11, (156171/568100:ℚ)),
  (.strong 11, (297849/1136200:ℚ)),
  (.deficit 12, (6287/37375:ℚ)),
  (.pair 12, (224036/710125:ℚ)),
  (.mean 13, (1002013/2840500:ℚ)),
  (.strong 13, (1268087/5681000:ℚ)),
  (.mean 14, (9340233/24144250:ℚ)),
  (.strong 14, (9955617/48288500:ℚ)),
  (.mean 15, (40901/1114350:ℚ)),
  (.pair 15, (11045797/28973100:ℚ)),
  (.mean 16, (1661989/17809935:ℚ)),
  (.pair 16, (6285769/17809935:ℚ)),
  (.mean 17, (70050813/148416125:ℚ)),
  (.strong 17, (24280956/148416125:ℚ)),
  (.mean 18, (6193933529/30276889500:ℚ)),
  (.pair 18, (400195711/1376222250:ℚ)),
  (.strong 18, (394451087/60553779000:ℚ)),
  (.mean 19, (3656043/15622750:ℚ)),
  (.pair 19, (8829507/31245500:ℚ)),
  (.mean 20, (425889/1562275:ℚ)),
  (.pair 20, (31641/120175:ℚ)),
  (.mean 21, (480697/1562275:ℚ)),
  (.pair 21, (29533/120175:ℚ)),
  (.mean 22, (2411717/7101250:ℚ)),
  (.pair 22, (251041/1092500:ℚ)),
  (.mean 23, (8757/23750:ℚ)),
  (.pair 23, (132909/617500:ℚ)),
  (.mean 24, (8449/21375:ℚ)),
  (.pair 24, (56119/277875:ℚ)),
  (.mean 25, (23317/55575:ℚ)),
  (.pair 25, (10549/55575:ℚ)),
  (.gapY 0, (1:ℚ)),
  (.gapY 1, (1:ℚ)),
  (.gapY 2, (1:ℚ)),
  (.gapY 3, (1:ℚ)),
  (.gapY 4, (1:ℚ)),
  (.gapX 5, (74/95:ℚ)),
  (.gapY 5, (21/95:ℚ)),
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
  (.gapX 25, (1:ℚ))]

theorem cert26_valid:validCertificate cert26:=by
  apply cert_valid_of_all
  decide +kernel

theorem cert26_eq:∀ k,certVector cert26 k=target (47/4275:ℚ) k:=by
  intro k
  rw [←certVectorFast_eq,←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_26_sorted {F:ℝ→ℝ}{c:Fin 26→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 26)),(c i:ℝ)≤B)
    (act:∀ i:Fin 26, B≤F (c i))(sorted:Antitone c):
    4228*M.RB univ≤4275*M.HB univ:=by
  have H:=strong_sorted_bound (by decide : 0<26) (47/4275:ℚ) cert26 cert26_valid cert26_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms cert26_valid
#print axioms cert26_eq
#print axioms strong_active_26_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
