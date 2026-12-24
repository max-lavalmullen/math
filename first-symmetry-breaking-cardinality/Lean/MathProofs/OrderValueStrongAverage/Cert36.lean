import MathProofs.OrderValueStrongAverage.Model
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cert36:List (Row 36 × ℚ) := [
  (.deficit 0, (9217688923/37475518080:ℚ)),
  (.mean 0, (3772257/34318240:ℚ)),
  (.strong 0, (17533886473/74951036160:ℚ)),
  (.orderedY 0 1, (267876289/308864160:ℚ)),
  (.strong 1, (1463/3552:ℚ)),
  (.orderedY 1 2, (102721813/102954720:ℚ)),
  (.orderedX 2 3, (1463/1776:ℚ)),
  (.orderedY 2 3, (20351201/514773600:ℚ)),
  (.deficit 3, (102570727/102954720:ℚ)),
  (.orderedX 3 4, (22349831/34318240:ℚ)),
  (.strong 4, (24139123/46495680:ℚ)),
  (.orderedX 4 5, (2314003/5299140:ℚ)),
  (.strong 5, (242019399/480455360:ℚ)),
  (.orderedX 5 6, (789251/3119840:ℚ)),
  (.strong 6, (1187675911/2470913280:ℚ)),
  (.orderedX 6 7, (28517761/247091328:ℚ)),
  (.strong 7, (232062025/494182656:ℚ)),
  (.orderedY 7 8, (15674023/514773600:ℚ)),
  (.deficit 8, (1463/1776:ℚ)),
  (.deficit 9, (7496498/9652005:ℚ)),
  (.pair 9, (7271197/308864160:ℚ)),
  (.deficit 10, (245443843/365021280:ℚ)),
  (.pair 10, (55246547/730042560:ℚ)),
  (.mean 11, (213353033/1703432640:ℚ)),
  (.strong 11, (396622929/1135621760:ℚ)),
  (.deficit 12, (4623973/9634800:ℚ)),
  (.pair 12, (1656401/9634800:ℚ)),
  (.deficit 13, (487483/2752800:ℚ)),
  (.old 13, (593389/2752800:ℚ)),
  (.old 14, (105496493/411818880:ℚ)),
  (.strong 14, (22750961/823637760:ℚ)),
  (.deficit 15, (145831327/617728320:ℚ)),
  (.pair 15, (363029333/1235456640:ℚ)),
  (.deficit 16, (25692197/154432080:ℚ)),
  (.pair 16, (342983/1043460:ℚ)),
  (.deficit 17, (514641/5046800:ℚ)),
  (.pair 17, (1366019/3785100:ℚ)),
  (.mean 18, (6706453/38539200:ℚ)),
  (.old 18, (25040647/115617600:ℚ)),
  (.mean 19, (20668559/96091072:ℚ)),
  (.old 19, (175462631/864819648:ℚ)),
  (.mean 20, (1197937751/4735917120:ℚ)),
  (.old 20, (300369701/1578639040:ℚ)),
  (.mean 21, (3349201/11636160:ℚ)),
  (.old 21, (76913341/430537920:ℚ)),
  (.mean 22, (598953647/1871904000:ℚ)),
  (.old 22, (314349451/1871904000:ℚ)),
  (.mean 23, (8507482589/24334752000:ℚ)),
  (.old 23, (1282060379/8111584000:ℚ)),
  (.mean 24, (91725857/243347520:ℚ)),
  (.old 24, (36244801/243347520:ℚ)),
  (.mean 25, (579660919/1441366080:ℚ)),
  (.old 25, (67520069/480455360:ℚ)),
  (.mean 26, (7113716069/16719846528:ℚ)),
  (.old 26, (2219815265/16719846528:ℚ)),
  (.mean 27, (26692918669/59713737600:ℚ)),
  (.old 27, (22496945131/179141212800:ℚ)),
  (.mean 28, (80126597/171591200:ℚ)),
  (.old 28, (183670759/1544320800:ℚ)),
  (.mean 29, (1069073/2202240:ℚ)),
  (.old 29, (82783/734080:ℚ)),
  (.mean 30, (24350609/48449280:ℚ)),
  (.old 30, (5186677/48449280:ℚ)),
  (.mean 31, (810407/1562880:ℚ)),
  (.old 31, (159011/1562880:ℚ)),
  (.mean 32, (1409021/2641800:ℚ)),
  (.old 32, (170487/1761200:ℚ)),
  (.mean 33, (963661/1761200:ℚ)),
  (.old 33, (730721/7925400:ℚ)),
  (.mean 34, (368011/657120:ℚ)),
  (.old 34, (173299/1971360:ℚ)),
  (.mean 35, (375911/657120:ℚ)),
  (.old 35, (55133/657120:ℚ)),
  (.gapY 0, (1:ℚ)),
  (.gapY 1, (1:ℚ)),
  (.gapY 2, (1:ℚ)),
  (.gapY 3, (1:ℚ)),
  (.gapY 4, (1:ℚ)),
  (.gapY 5, (1:ℚ)),
  (.gapX 6, (97/148:ℚ)),
  (.gapY 6, (51/148:ℚ)),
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
  (.gapX 27, (1:ℚ)),
  (.gapX 28, (1:ℚ)),
  (.gapX 29, (1:ℚ)),
  (.gapX 30, (1:ℚ)),
  (.gapX 31, (1:ℚ)),
  (.gapX 32, (1:ℚ)),
  (.gapX 33, (1:ℚ)),
  (.gapX 34, (1:ℚ)),
  (.gapX 35, (1:ℚ))]

theorem cert36_valid:validCertificate cert36:=by
  apply cert_valid_of_all
  decide +kernel

theorem cert36_eq:∀ k,certVector cert36 k=target (231/27380:ℚ) k:=by
  intro k
  rw [←certVectorFast_eq,←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_36_sorted {F:ℝ→ℝ}{c:Fin 36→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 36)),(c i:ℝ)≤B)
    (act:∀ i:Fin 36, B≤F (c i))(sorted:Antitone c):
    27149*M.RB univ≤27380*M.HB univ:=by
  have H:=strong_sorted_bound (by decide : 0<36) (231/27380:ℚ) cert36 cert36_valid cert36_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms cert36_valid
#print axioms cert36_eq
#print axioms strong_active_36_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
