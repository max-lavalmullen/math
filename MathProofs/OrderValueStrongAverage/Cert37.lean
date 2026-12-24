import MathProofs.OrderValueStrongAverage.Model
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cert37:List (Row 37 × ℚ) := [
  (.deficit 0, (6630/8029:ℚ)),
  (.orderedY 0 1, (8116/8029:ℚ)),
  (.strong 1, (3315/8029:ℚ)),
  (.orderedY 1 2, (746/651:ℚ)),
  (.strong 2, (3315/8029:ℚ)),
  (.orderedY 2 3, (8070/8029:ℚ)),
  (.strong 3, (3315/8029:ℚ)),
  (.orderedY 3 4, (106686/136493:ℚ)),
  (.pair 4, (2509323/46544113:ℚ)),
  (.strong 4, (16707732/46544113:ℚ)),
  (.orderedY 4 5, (162638359/325808791:ℚ)),
  (.deficit 5, (2739187347/5212940656:ℚ)),
  (.orderedX 5 6, (1565432973/5212940656:ℚ)),
  (.strong 6, (5103734103/10425881312:ℚ)),
  (.orderedX 6 7, (54737085/372352904:ℚ)),
  (.strong 7, (304425017/657093360:ℚ)),
  (.orderedX 7 8, (128962093/2792646780:ℚ)),
  (.deficit 8, (2435008693/2792646780:ℚ)),
  (.pair 9, (3017391/372352904:ℚ)),
  (.strong 9, (150719049/372352904:ℚ)),
  (.deficit 10, (393472787/558529356:ℚ)),
  (.pair 10, (67736533/1117058712:ℚ)),
  (.strong 11, (63539239/177713886:ℚ)),
  (.orderedX 11 12, (9834971/88856943:ℚ)),
  (.pair 12, (477258043/1777138860:ℚ)),
  (.strong 12, (354833767/1777138860:ℚ)),
  (.deficit 13, (29384907/69691720:ℚ)),
  (.pair 13, (28163493/139383440:ℚ)),
  (.deficit 14, (6502815/67700528:ℚ)),
  (.old 14, (2352445/9671504:ℚ)),
  (.pair 15, (314424323/1117058712:ℚ)),
  (.strong 15, (146784997/1117058712:ℚ)),
  (.deficit 16, (4279469/22294239:ℚ)),
  (.pair 16, (2673271/8435658:ℚ)),
  (.pair 17, (232249459/1040397820:ℚ)),
  (.old 17, (197308241/1560596730:ℚ)),
  (.pair 18, (120362463/383304460:ℚ)),
  (.old 18, (12631879/191652230:ℚ)),
  (.mean 19, (3005714353/123807340580:ℚ)),
  (.pair 19, (21619447117/61903670290:ℚ)),
  (.old 19, (12751229779/371422021740:ℚ)),
  (.mean 20, (7120311757/29974408772:ℚ)),
  (.old 20, (17631255083/89923226316:ℚ)),
  (.mean 21, (9358671699/34256467168:ℚ)),
  (.old 21, (6309611087/34256467168:ℚ)),
  (.mean 22, (1036084491/3385026400:ℚ)),
  (.old 22, (586374503/3385026400:ℚ)),
  (.mean 23, (569400417/1692513200:ℚ)),
  (.old 23, (276067861/1692513200:ℚ)),
  (.mean 24, (310999/853368:ℚ)),
  (.old 24, (2755727/17920728:ℚ)),
  (.mean 25, (554917673/1421711088:ℚ)),
  (.old 25, (619069687/4265133264:ℚ)),
  (.mean 26, (62623350997/151175279024:ℚ)),
  (.old 26, (62210638283/453525837072:ℚ)),
  (.mean 27, (4123157100/9448454939:ℚ)),
  (.old 27, (1226322410/9448454939:ℚ)),
  (.mean 28, (170125601/372352904:ℚ)),
  (.old 28, (137347279/1117058712:ℚ)),
  (.mean 29, (708828517/1489411616:ℚ)),
  (.old 29, (521063003/4468234848:ℚ)),
  (.mean 30, (8385351/21903112:ℚ)),
  (.pair 30, (262197/1183952:ℚ)),
  (.mean 31, (12251109/24022768:ℚ)),
  (.old 31, (9763/92752:ℚ)),
  (.mean 32, (55203759/105099610:ℚ)),
  (.old 32, (284531/2840530:ℚ)),
  (.mean 33, (606411/1124060:ℚ)),
  (.old 33, (2899/30380:ℚ)),
  (.mean 34, (124267/224812:ℚ)),
  (.old 34, (61373/674436:ℚ)),
  (.mean 35, (218894/457653:ℚ)),
  (.pair 35, (79508/457653:ℚ)),
  (.mean 36, (175971/305102:ℚ)),
  (.old 36, (25323/305102:ℚ)),
  (.gapY 0, (1:ℚ)),
  (.gapY 1, (1:ℚ)),
  (.gapY 2, (1:ℚ)),
  (.gapY 3, (1:ℚ)),
  (.gapY 4, (1:ℚ)),
  (.gapY 5, (1:ℚ)),
  (.gapX 6, (120/217:ℚ)),
  (.gapY 6, (97/217:ℚ)),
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
  (.gapX 35, (1:ℚ)),
  (.gapX 36, (1:ℚ))]

theorem cert37_valid:validCertificate cert37:=by
  apply cert_valid_of_all
  decide +kernel

theorem cert37_eq:∀ k,certVector cert37 k=target (34/4123:ℚ) k:=by
  intro k
  rw [←certVectorFast_eq,←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_37_sorted {F:ℝ→ℝ}{c:Fin 37→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 37)),(c i:ℝ)≤B)
    (act:∀ i:Fin 37, B≤F (c i))(sorted:Antitone c):
    4089*M.RB univ≤4123*M.HB univ:=by
  have H:=strong_sorted_bound (by decide : 0<37) (34/4123:ℚ) cert37 cert37_valid cert37_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms cert37_valid
#print axioms cert37_eq
#print axioms strong_active_37_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
