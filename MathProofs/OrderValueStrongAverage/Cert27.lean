import MathProofs.OrderValueStrongAverage.Model
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cert27:List (Row 27 × ℚ) := [
  (.mean 0, (19224443/38836512:ℚ)),
  (.strong 0, (35800051/233019072:ℚ)),
  (.orderedY 0 1, (22354619/116509536:ℚ)),
  (.deficit 1, (720394657/11068405920:ℚ)),
  (.strong 1, (8159576443/22136811840:ℚ)),
  (.orderedY 1 2, (11268635/38836512:ℚ)),
  (.strong 2, (7105/17712:ℚ)),
  (.orderedY 2 3, (215399009/970912800:ℚ)),
  (.strong 3, (7105/17712:ℚ)),
  (.orderedY 3 4, (14091133/116509536:ℚ)),
  (.strong 4, (7105/17712:ℚ)),
  (.orderedY 4 5, (23103151/582547680:ℚ)),
  (.deficit 5, (7105/8856:ℚ)),
  (.deficit 6, (89663581/116509536:ℚ)),
  (.old 6, (423311/38836512:ℚ)),
  (.old 7, (93437351/1456369200:ℚ)),
  (.strong 7, (888105197/2912738400:ℚ)),
  (.old 8, (3276007/28007100:ℚ)),
  (.strong 8, (25283083/112028400:ℚ)),
  (.deficit 9, (618163/974160:ℚ)),
  (.mean 9, (163387/974160:ℚ)),
  (.deficit 10, (18987269/32363760:ℚ)),
  (.mean 10, (62798029/291273840:ℚ)),
  (.deficit 11, (2870599/5295888:ℚ)),
  (.mean 11, (459397/1765296:ℚ)),
  (.mean 12, (13546763/264794400:ℚ)),
  (.old 12, (22099193/88264800:ℚ)),
  (.mean 13, (8811341/81475200:ℚ)),
  (.old 13, (2094617/9052800:ℚ)),
  (.mean 14, (577531367/3601203840:ℚ)),
  (.old 14, (256849537/1200401280:ℚ)),
  (.mean 15, (187349561/900300960:ℚ)),
  (.old 15, (178314913/900300960:ℚ)),
  (.mean 16, (139253947/553420296:ℚ)),
  (.old 16, (4232564/23059179:ℚ)),
  (.mean 17, (278868919/2305917900:ℚ)),
  (.pair 17, (9426750361/27671014800:ℚ)),
  (.deficit 18, (461106661/1456369200:ℚ)),
  (.mean 18, (707310589/1456369200:ℚ)),
  (.mean 19, (209832989/582547680:ℚ)),
  (.old 19, (3179431/21575840:ℚ)),
  (.deficit 20, (80041087/291273840:ℚ)),
  (.mean 20, (51214121/97091280:ℚ)),
  (.mean 21, (7479941/17924544:ℚ)),
  (.old 21, (255577/1991616:ℚ)),
  (.mean 22, (18010363/40737600:ℚ)),
  (.old 22, (543431/4526400:ℚ)),
  (.mean 23, (5350471/11512800:ℚ)),
  (.old 23, (143927/1279200:ℚ)),
  (.mean 24, (558859/1151280:ℚ)),
  (.old 24, (121597/1151280:ℚ)),
  (.mean 25, (232261/460512:ℚ)),
  (.old 25, (45733/460512:ℚ)),
  (.mean 26, (18481/35424:ℚ)),
  (.old 26, (3313/35424:ℚ)),
  (.gapY 0, (1:ℚ)),
  (.gapY 1, (1:ℚ)),
  (.gapY 2, (1:ℚ)),
  (.gapY 3, (1:ℚ)),
  (.gapY 4, (1:ℚ)),
  (.gapX 5, (217/328:ℚ)),
  (.gapY 5, (111/328:ℚ)),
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
  (.gapX 26, (1:ℚ))]

theorem cert27_valid:validCertificate cert27:=by
  apply cert_valid_of_all
  decide +kernel

theorem cert27_eq:∀ k,certVector cert27 k=target (7/656:ℚ) k:=by
  intro k
  rw [←certVectorFast_eq,←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_27_sorted {F:ℝ→ℝ}{c:Fin 27→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 27)),(c i:ℝ)≤B)
    (act:∀ i:Fin 27, B≤F (c i))(sorted:Antitone c):
    649*M.RB univ≤656*M.HB univ:=by
  have H:=strong_sorted_bound (by decide : 0<27) (7/656:ℚ) cert27 cert27_valid cert27_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms cert27_valid
#print axioms cert27_eq
#print axioms strong_active_27_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
