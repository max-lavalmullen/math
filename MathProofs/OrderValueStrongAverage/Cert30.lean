import MathProofs.OrderValueStrongAverage.Model
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cert30:List (Row 30 × ℚ) := [
  (.mean 0, (730981/1842399:ℚ)),
  (.strong 0, (761939/3684798:ℚ)),
  (.orderedY 0 1, (707651/1842399:ℚ)),
  (.deficit 1, (263329597/1225195335:ℚ)),
  (.strong 1, (64158749/1225195335:ℚ)),
  (.orderedX 1 2, (903977/1842399:ℚ)),
  (.deficit 2, (71096/78735:ℚ)),
  (.orderedX 2 3, (3666253/9211995:ℚ)),
  (.strong 3, (11130853/18423990:ℚ)),
  (.orderedY 3 4, (475003/1842399:ℚ)),
  (.strong 4, (220/543:ℚ)),
  (.orderedY 4 5, (558871/4298931:ℚ)),
  (.deficit 5, (440/543:ℚ)),
  (.orderedY 5 6, (520706/12896793:ℚ)),
  (.deficit 6, (440/543:ℚ)),
  (.old 7, (118403/9211995:ℚ)),
  (.strong 7, (2369797/6141330:ℚ)),
  (.old 8, (612032/9211995:ℚ)),
  (.strong 8, (938084/3070665:ℚ)),
  (.old 9, (72764/614133:ℚ)),
  (.strong 9, (46558/204711:ℚ)),
  (.old 10, (103172/614133:ℚ)),
  (.strong 10, (31354/204711:ℚ)),
  (.old 11, (922112/4298931:ℚ)),
  (.strong 11, (119524/1432977:ℚ)),
  (.deficit 12, (35628344/64483965:ℚ)),
  (.mean 12, (16623856/64483965:ℚ)),
  (.mean 13, (137773/3306870:ℚ)),
  (.old 13, (2541827/9920610:ℚ)),
  (.deficit 14, (338896/2409291:ℚ)),
  (.pair 14, (806692/2409291:ℚ)),
  (.deficit 15, (175286/2409291:ℚ)),
  (.pair 15, (888497/2409291:ℚ)),
  (.mean 16, (174776/897579:ℚ)),
  (.old 16, (552544/2692737:ℚ)),
  (.deficit 17, (66840058/175027905:ℚ)),
  (.mean 17, (74987342/175027905:ℚ)),
  (.mean 18, (660648/2388295:ℚ)),
  (.old 18, (3823856/21494655:ℚ)),
  (.mean 19, (149221/477659:ℚ)),
  (.old 19, (713497/4298931:ℚ)),
  (.mean 20, (3791520/10986157:ℚ)),
  (.old 20, (15332120/98875413:ℚ)),
  (.mean 21, (10594945/28250118:ℚ)),
  (.old 21, (12296495/84750354:ℚ)),
  (.mean 22, (490924/1842399:ℚ)),
  (.pair 22, (500998/1842399:ℚ)),
  (.mean 23, (40391/94482:ℚ)),
  (.old 23, (36169/283446:ℚ)),
  (.mean 24, (1060/2353:ℚ)),
  (.old 24, (2540/21177:ℚ)),
  (.mean 25, (69908/148239:ℚ)),
  (.old 25, (50212/444717:ℚ)),
  (.mean 26, (162362/330687:ℚ)),
  (.old 26, (105598/992061:ℚ)),
  (.mean 27, (280442/551145:ℚ)),
  (.old 27, (102/1015:ℚ)),
  (.mean 28, (1282124/2440785:ℚ)),
  (.old 28, (231892/2440785:ℚ)),
  (.mean 29, (9098/16833:ℚ)),
  (.old 29, (1514/16833:ℚ)),
  (.gapY 0, (1:ℚ)),
  (.gapY 1, (1:ℚ)),
  (.gapY 2, (1:ℚ)),
  (.gapY 3, (1:ℚ)),
  (.gapY 4, (1:ℚ)),
  (.gapX 5, (56/181:ℚ)),
  (.gapY 5, (125/181:ℚ)),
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
  (.gapX 29, (1:ℚ))]

theorem cert30_valid:validCertificate cert30:=by
  apply cert_valid_of_all
  decide +kernel

theorem cert30_eq:∀ k,certVector cert30 k=target (55/5611:ℚ) k:=by
  intro k
  rw [←certVectorFast_eq,←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem strong_active_30_sorted {F:ℝ→ℝ}{c:Fin 30→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 30)),(c i:ℝ)≤B)
    (act:∀ i:Fin 30, B≤F (c i))(sorted:Antitone c):
    5556*M.RB univ≤5611*M.HB univ:=by
  have H:=strong_sorted_bound (by decide : 0<30) (55/5611:ℚ) cert30 cert30_valid cert30_eq M hF muB bounds act sorted
  norm_num at H
  linarith only [H]

#print axioms cert30_valid
#print axioms cert30_eq
#print axioms strong_active_30_sorted
end
end StrongAverage
end HeterogeneousSure
end OrderValue
