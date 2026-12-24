import MathProofs.OrderValueStrongAverage.Model
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cert25:List (Row 25 × ℚ) := [
  (.mean 0, (5416007/32444720:ℚ)),
  (.strong 0, (20405173/64889440:ℚ)),
  (.orderedY 0 1, (15191349/32444720:ℚ)),
  (.pair 1, (729/1832:ℚ)),
  (.orderedY 1 2, (2774127/16222360:ℚ)),
  (.strong 2, (729/1832:ℚ)),
  (.orderedY 2 3, (20195193/162223600:ℚ)),
  (.strong 3, (24088437/64889440:ℚ)),
  (.orderedX 3 4, (1732743/32444720:ℚ)),
  (.deficit 4, (27553923/32444720:ℚ)),
  (.orderedY 4 5, (172323/32444720:ℚ)),
  (.deficit 5, (729/916:ℚ)),
  (.pair 6, (146857/3244472:ℚ)),
  (.strong 6, (572101/1622236:ℚ)),
  (.old 7, (2269119/23174800:ℚ)),
  (.strong 7, (11636343/46349600:ℚ)),
  (.mean 8, (78879/526700:ℚ)),
  (.strong 8, (42537/131675:ℚ)),
  (.mean 9, (184783/926992:ℚ)),
  (.strong 9, (552965/1853984:ℚ)),
  (.mean 10, (14817357/60254480:ℚ)),
  (.strong 10, (33136263/120508960:ℚ)),
  (.mean 11, (2421/8372:ℚ)),
  (.strong 11, (242847/958594:ℚ)),
  (.mean 12, (1213197/3686900:ℚ)),
  (.strong 12, (430257/1843450:ℚ)),
  (.mean 13, (10783719/29495200:ℚ)),
  (.strong 13, (12690081/58990400:ℚ)),
  (.mean 14, (12574971/31517728:ℚ)),
  (.strong 14, (12508461/63035456:ℚ)),
  (.mean 15, (33831089/78794320:ℚ)),
  (.strong 15, (28877491/157588640:ℚ)),
  (.mean 16, (2012079/4403212:ℚ)),
  (.strong 16, (186528/1100803:ℚ)),
  (.mean 17, (37017501/220160600:ℚ)),
  (.pair 17, (138197649/440321200:ℚ)),
  (.mean 18, (934106791/3082248400:ℚ)),
  (.pair 18, (44392023/220160600:ℚ)),
  (.strong 18, (55185733/1232899360:ℚ)),
  (.mean 19, (4491/17633:ℚ)),
  (.pair 19, (38169/141064:ℚ)),
  (.mean 20, (43065/147476:ℚ)),
  (.pair 20, (9288/36869:ℚ)),
  (.mean 21, (151047/463496:ℚ)),
  (.pair 21, (217827/926992:ℚ)),
  (.mean 22, (187857/526700:ℚ)),
  (.pair 22, (115659/526700:ℚ)),
  (.mean 23, (229041/595400:ℚ)),
  (.pair 23, (244809/1190800:ℚ)),
  (.mean 24, (4885/11908:ℚ)),
  (.pair 24, (574/2977:ℚ)),
  (.gapY 0, (1:ℚ)),
  (.gapY 1, (1:ℚ)),
  (.gapY 2, (1:ℚ)),
  (.gapY 3, (1:ℚ)),
  (.gapY 4, (1:ℚ)),
  (.gapX 5, (821/916:ℚ)),
  (.gapY 5, (95/916:ℚ)),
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
  (.gapX 24, (1:ℚ))]

theorem cert25_valid:validCertificate cert25:=by
  apply cert_valid_of_all
  decide +kernel

theorem cert25_eq:∀ k,certVector cert25 k=target (135/11908:ℚ) k:=by
  intro k
  rw [←certVectorFast_eq,←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_25_sorted {F:ℝ→ℝ}{c:Fin 25→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 25)),(c i:ℝ)≤B)
    (act:∀ i:Fin 25, B≤F (c i))(sorted:Antitone c):
    11773*M.RB univ≤11908*M.HB univ:=by
  have H:=strong_sorted_bound (by decide : 0<25) (135/11908:ℚ) cert25 cert25_valid cert25_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms cert25_valid
#print axioms cert25_eq
#print axioms strong_active_25_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
