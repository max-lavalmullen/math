import MathProofs.OrderValueStrongAverage.Model
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cert29:List (Row 29 × ℚ) := [
  (.deficit 0, (24645/30508:ℚ)),
  (.orderedY 0 1, (22809/30508:ℚ)),
  (.strong 1, (24645/61016:ℚ)),
  (.orderedY 1 2, (6483/7627:ℚ)),
  (.deficit 2, (24645/30508:ℚ)),
  (.orderedY 2 3, (87451/114405:ℚ)),
  (.deficit 3, (19219164779/62298556320:ℚ)),
  (.old 3, (31106911021/186895668960:ℚ)),
  (.orderedY 3 4, (87863072419/186895668960:ℚ)),
  (.old 4, (3246838367/12459711264:ℚ)),
  (.strong 4, (108233353/8306474176:ℚ)),
  (.orderedY 4 5, (48331159/499721040:ℚ)),
  (.strong 5, (24645/61016:ℚ)),
  (.orderedY 5 6, (11710897/499721040:ℚ)),
  (.strong 6, (24645/61016:ℚ)),
  (.old 7, (2136481/71388720:ℚ)),
  (.strong 7, (17086619/47592480:ℚ)),
  (.old 8, (5454491/65439660:ℚ)),
  (.strong 8, (3041671/10906610:ℚ)),
  (.deficit 9, (88053467/130879320:ℚ)),
  (.mean 9, (17673583/130879320:ℚ)),
  (.old 10, (273746/1487265:ℚ)),
  (.strong 10, (506941/3966040:ℚ)),
  (.old 11, (19154411/83286840:ℚ)),
  (.strong 11, (3272539/55524560:ℚ)),
  (.deficit 12, (33430021/62465130:ℚ)),
  (.mean 12, (34061233/124930260:ℚ)),
  (.mean 13, (657683/10250688:ℚ)),
  (.old 13, (7623037/30752064:ℚ)),
  (.pair 14, (7225569/20745440:ℚ)),
  (.strong 14, (1153731/20745440:ℚ)),
  (.deficit 15, (39794537/93354480:ℚ)),
  (.mean 15, (1228247/3219120:ℚ)),
  (.mean 16, (24196421/113032140:ℚ)),
  (.old 16, (16778326/84774105:ℚ)),
  (.mean 17, (19275901/75354760:ℚ)),
  (.old 17, (41597249/226064280:ℚ)),
  (.mean 18, (1165703/3966040:ℚ)),
  (.old 18, (2038147/11898120:ℚ)),
  (.mean 19, (50193673/152692540:ℚ)),
  (.old 19, (18288638/114519405:ℚ)),
  (.pair 20, (24645/61016:ℚ)),
  (.orderedY 20 21, (2227172621/21071570520:ℚ)),
  (.mean 21, (34628303/63183120:ℚ)),
  (.old 21, (475957913/5496931440:ℚ)),
  (.mean 22, (99002179/237962400:ℚ)),
  (.old 22, (93228821/713887200:ℚ)),
  (.mean 23, (34925127/79320800:ℚ)),
  (.old 23, (335079/2735200:ℚ)),
  (.mean 24, (137578/297453:ℚ)),
  (.old 24, (14167/123084:ℚ)),
  (.mean 25, (16087481/33314736:ℚ)),
  (.old 25, (373271/3446352:ℚ)),
  (.mean 26, (214241/427112:ℚ)),
  (.old 26, (130789/1281336:ℚ)),
  (.mean 27, (112778/266945:ℚ)),
  (.pair 27, (411463/2135560:ℚ)),
  (.mean 28, (67669/152540:ℚ)),
  (.pair 28, (13889/76270:ℚ)),
  (.gapY 0, (1:ℚ)),
  (.gapY 1, (1:ℚ)),
  (.gapY 2, (1:ℚ)),
  (.gapY 3, (1:ℚ)),
  (.gapY 4, (1:ℚ)),
  (.gapX 5, (449/1052:ℚ)),
  (.gapY 5, (603/1052:ℚ)),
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
  (.gapX 28, (1:ℚ))]

theorem cert29_valid:validCertificate cert29:=by
  apply cert_valid_of_all
  decide +kernel

theorem cert29_eq:∀ k,certVector cert29 k=target (53/5260:ℚ) k:=by
  intro k
  rw [←certVectorFast_eq,←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_29_sorted {F:ℝ→ℝ}{c:Fin 29→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 29)),(c i:ℝ)≤B)
    (act:∀ i:Fin 29, B≤F (c i))(sorted:Antitone c):
    5207*M.RB univ≤5260*M.HB univ:=by
  have H:=strong_sorted_bound (by decide : 0<29) (53/5260:ℚ) cert29 cert29_valid cert29_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms cert29_valid
#print axioms cert29_eq
#print axioms strong_active_29_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
