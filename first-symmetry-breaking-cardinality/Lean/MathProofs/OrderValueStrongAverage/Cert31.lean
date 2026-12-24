import MathProofs.OrderValueStrongAverage.Model
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cert31:List (Row 31 × ℚ) := [
  (.mean 0, (36152381/98170800:ℚ)),
  (.strong 0, (87251063/392683200:ℚ)),
  (.orderedY 0 1, (87850493/196341600:ℚ)),
  (.strong 1, (5643/13888:ℚ)),
  (.orderedY 1 2, (219702541/392683200:ℚ)),
  (.deficit 2, (1014508961/33718397440:ℚ)),
  (.strong 2, (162748540433/1011551923200:ℚ)),
  (.orderedX 2 3, (90469577/196341600:ℚ)),
  (.deficit 3, (693583/719200:ℚ)),
  (.orderedX 3 4, (60677243/196341600:ℚ)),
  (.strong 4, (55058267/98170800:ℚ)),
  (.orderedY 4 5, (687648973/4123173600:ℚ)),
  (.deficit 5, (12393623363/16492694400:ℚ)),
  (.orderedX 5 6, (1009065937/16492694400:ℚ)),
  (.strong 6, (14411755237/32985388800:ℚ)),
  (.orderedY 6 7, (1208537/294512400:ℚ)),
  (.deficit 7, (5643/6944:ℚ)),
  (.deficit 8, (3121409/4090450:ℚ)),
  (.mean 8, (3242731/65447200:ℚ)),
  (.old 9, (2666891/26178880:ℚ)),
  (.strong 9, (13273437/52357760:ℚ)),
  (.old 10, (11923027/78536640:ℚ)),
  (.strong 10, (1335869/7479680:ℚ)),
  (.old 11, (9109861/45813040:ℚ)),
  (.strong 11, (19800219/183252160:ℚ)),
  (.deficit 12, (261085373/458130400:ℚ)),
  (.mean 12, (3475361/14316575:ℚ)),
  (.mean 13, (31965797/1691558400:ℚ)),
  (.old 13, (1342669003/5074675200:ℚ)),
  (.mean 14, (20630203/273871360:ℚ)),
  (.old 14, (201929717/821614080:ℚ)),
  (.mean 15, (140569/1104320:ℚ)),
  (.old 15, (23462351/102701760:ℚ)),
  (.deficit 16, (275143/647280:ℚ)),
  (.mean 16, (3512113/9061920:ℚ)),
  (.mean 17, (4406589/20137600:ℚ)),
  (.old 17, (3986037/20137600:ℚ)),
  (.mean 18, (474542541/1832521600:ℚ)),
  (.old 18, (10910163/59113600:ℚ)),
  (.mean 19, (54189853/183252160:ℚ)),
  (.old 19, (94728917/549756480:ℚ)),
  (.deficit 20, (678968593/2107399840:ℚ)),
  (.mean 20, (516798631/1053699920:ℚ)),
  (.mean 21, (123930243/344065280:ℚ)),
  (.old 21, (363235473/2408456960:ℚ)),
  (.mean 22, (3050649923/7853664000:ℚ)),
  (.old 22, (3331583077/23560992000:ℚ)),
  (.mean 23, (271168171/654472000:ℚ)),
  (.old 23, (260684579/1963416000:ℚ)),
  (.mean 24, (441109/1006880:ℚ)),
  (.old 24, (188563/1510320:ℚ)),
  (.mean 25, (17437783/37914240:ℚ)),
  (.old 25, (431387/3669120:ℚ)),
  (.mean 26, (1300849/3524080:ℚ)),
  (.pair 26, (100837/454720:ℚ)),
  (.mean 27, (35135661/70481600:ℚ)),
  (.old 27, (238073/2273600:ℚ)),
  (.mean 28, (5191197/10068800:ℚ)),
  (.old 28, (997051/10068800:ℚ)),
  (.mean 29, (590337/1111040:ℚ)),
  (.old 29, (14883/158720:ℚ)),
  (.mean 30, (126941/277760:ℚ)),
  (.pair 30, (98779/555520:ℚ)),
  (.gapY 0, (1:ℚ)),
  (.gapY 1, (1:ℚ)),
  (.gapY 2, (1:ℚ)),
  (.gapY 3, (1:ℚ)),
  (.gapY 4, (1:ℚ)),
  (.gapX 5, (43/224:ℚ)),
  (.gapY 5, (181/224:ℚ)),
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
  (.gapX 30, (1:ℚ))]

theorem cert31_valid:validCertificate cert31:=by
  apply cert_valid_of_all
  decide +kernel

theorem cert31_eq:∀ k,certVector cert31 k=target (171/17920:ℚ) k:=by
  intro k
  rw [←certVectorFast_eq,←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_31_sorted {F:ℝ→ℝ}{c:Fin 31→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 31)),(c i:ℝ)≤B)
    (act:∀ i:Fin 31, B≤F (c i))(sorted:Antitone c):
    17749*M.RB univ≤17920*M.HB univ:=by
  have H:=strong_sorted_bound (by decide : 0<31) (171/17920:ℚ) cert31 cert31_valid cert31_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms cert31_valid
#print axioms cert31_eq
#print axioms strong_active_31_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
