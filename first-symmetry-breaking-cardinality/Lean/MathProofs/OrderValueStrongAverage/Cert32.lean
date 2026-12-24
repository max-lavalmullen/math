import MathProofs.OrderValueStrongAverage.Model
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cert32:List (Row 32 × ℚ) := [
  (.mean 0, (517846/1556169:ℚ)),
  (.strong 0, (24005293/99594816:ℚ)),
  (.orderedY 0 1, (6464533/12449352:ℚ)),
  (.strong 1, (15045/36928:ℚ)),
  (.orderedY 1 2, (15885935/24898704:ℚ)),
  (.deficit 2, (17466739/62246760:ℚ)),
  (.orderedX 2 3, (133014869/248987040:ℚ)),
  (.deficit 3, (40559199/41497840:ℚ)),
  (.orderedX 3 4, (4627075/12449352:ℚ)),
  (.deficit 4, (204096069/236018965:ℚ)),
  (.strong 4, (7290299951/45315641280:ℚ)),
  (.orderedY 4 5, (10733011/49797408:ℚ)),
  (.deficit 5, (15045/18464:ℚ)),
  (.orderedY 5 6, (2741847/29048488:ℚ)),
  (.strong 6, (39536165/99594816:ℚ)),
  (.orderedX 6 7, (130025/6224676:ℚ)),
  (.deficit 7, (41616565/49797408:ℚ)),
  (.old 8, (8965309/273885744:ℚ)),
  (.strong 8, (130849387/365180992:ℚ)),
  (.strong 9, (15045/36928:ℚ)),
  (.orderedY 9 10, (3891963/45647624:ℚ)),
  (.pair 10, (16908999/76570208:ℚ)),
  (.strong 10, (49521/265408:ℚ)),
  (.old 11, (276549761/1510521376:ℚ)),
  (.strong 11, (200583561/1510521376:ℚ)),
  (.deficit 12, (38401113/290484880:ℚ)),
  (.old 12, (132196233/580969760:ℚ)),
  (.deficit 13, (158588019/290484880:ℚ)),
  (.mean 13, (156214887/580969760:ℚ)),
  (.mean 14, (1770071/33198272:ℚ)),
  (.old 14, (25280839/99594816:ℚ)),
  (.mean 15, (3528335/33198272:ℚ)),
  (.old 15, (23522575/99594816:ℚ)),
  (.mean 16, (97788907/630767168:ℚ)),
  (.old 16, (416178383/1892301504:ℚ)),
  (.mean 17, (630236177/3153835840:ℚ)),
  (.old 17, (1939600273/9461507520:ℚ)),
  (.mean 18, (4374606/18155305:ℚ)),
  (.old 18, (111134511/580969760:ℚ)),
  (.deficit 19, (32632059/91295248:ℚ)),
  (.mean 19, (83515887/182590496:ℚ)),
  (.mean 20, (148536063/474146288:ℚ)),
  (.old 20, (158541343/948292576:ℚ)),
  (.mean 21, (131712297/381780128:ℚ)),
  (.old 21, (3736941/23861258:ℚ)),
  (.mean 22, (310485633/829956800:ℚ)),
  (.old 22, (121929039/829956800:ℚ)),
  (.mean 23, (4324544921/10789438400:ℚ)),
  (.old 23, (4467000829/32368315200:ℚ)),
  (.mean 24, (550719349/1294732608:ℚ)),
  (.old 24, (504266141/3884197824:ℚ)),
  (.mean 25, (312273989/697163712:ℚ)),
  (.old 25, (255795121/2091491136:ℚ)),
  (.mean 26, (1756763/3748192:ℚ)),
  (.old 26, (324343/2811144:ℚ)),
  (.mean 27, (9142719/18740960:ℚ)),
  (.old 27, (510663/4685240:ℚ)),
  (.mean 28, (41956323/82995680:ℚ)),
  (.old 28, (1069623/10374460:ℚ)),
  (.mean 29, (298707/572384:ℚ)),
  (.old 29, (6987/71548:ℚ)),
  (.mean 30, (2797911/6296224:ℚ)),
  (.pair 30, (1166217/6296224:ℚ)),
  (.mean 31, (223827/406208:ℚ)),
  (.old 31, (35721/406208:ℚ)),
  (.gapY 0, (1:ℚ)),
  (.gapY 1, (1:ℚ)),
  (.gapY 2, (1:ℚ)),
  (.gapY 3, (1:ℚ)),
  (.gapY 4, (1:ℚ)),
  (.gapX 5, (43/577:ℚ)),
  (.gapY 5, (534/577:ℚ)),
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
  (.gapX 27, (1:ℚ)),
  (.gapX 28, (1:ℚ)),
  (.gapX 29, (1:ℚ)),
  (.gapX 30, (1:ℚ)),
  (.gapX 31, (1:ℚ))]

theorem cert32_valid:validCertificate cert32:=by
  apply cert_valid_of_all
  decide +kernel

theorem cert32_eq:∀ k,certVector cert32 k=target (59/6347:ℚ) k:=by
  intro k
  rw [←certVectorFast_eq,←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_32_sorted {F:ℝ→ℝ}{c:Fin 32→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 32)),(c i:ℝ)≤B)
    (act:∀ i:Fin 32, B≤F (c i))(sorted:Antitone c):
    6288*M.RB univ≤6347*M.HB univ:=by
  have H:=strong_sorted_bound (by decide : 0<32) (59/6347:ℚ) cert32 cert32_valid cert32_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms cert32_valid
#print axioms cert32_eq
#print axioms strong_active_32_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
