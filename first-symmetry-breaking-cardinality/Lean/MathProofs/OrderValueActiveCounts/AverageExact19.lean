import MathProofs.OrderValueActiveCounts.AverageDual19
import MathProofs.OrderValueActiveCounts.AverageWeights19
import MathProofs.OrderValueActiveCounts.AverageActiveRecurrences
import MathProofs.OrderValueActiveCounts.SortedRecurrences
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0

/-- Same sharp bound from subset-cardinality averages. -/
theorem average_exact_active_19_sorted {F:ℝ→ℝ}{c:Fin 19→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 19)),(c i:ℝ)≤B)
    (act:∀ i:Fin 19, B≤F (c i))(sorted:Antitone c):
    1197*M.RB univ≤1214*M.HB univ:=by
  let x:Fin 19→ℝ:=fun i=>deficit F B (c i)
  let y:Fin 19→ℝ:=fun i=>surplus F B (c i)
  let g:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetG M)
  let v:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetV M)
  have v0:v 0=0:=by
    simp [v,subsetAvg_zero,subsetV_empty M muB]
  have enum:(univ:Finset (Fin 19))=({0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18}:Finset (Fin 19)):=by decide
  have w1:subsetAvg (univ:Finset (Fin 19)) 1 (fun T=>F (top c T)-B)=(1/19:ℝ)*(y 0) + (1/19:ℝ)*(y 1) + (1/19:ℝ)*(y 2) + (1/19:ℝ)*(y 3) + (1/19:ℝ)*(y 4) + (1/19:ℝ)*(y 5) + (1/19:ℝ)*(y 6) + (1/19:ℝ)*(y 7) + (1/19:ℝ)*(y 8) + (1/19:ℝ)*(y 9) + (1/19:ℝ)*(y 10) + (1/19:ℝ)*(y 11) + (1/19:ℝ)*(y 12) + (1/19:ℝ)*(y 13) + (1/19:ℝ)*(y 14) + (1/19:ℝ)*(y 15) + (1/19:ℝ)*(y 16) + (1/19:ℝ)*(y 17) + (1/19:ℝ)*(y 18):=by
    rw [averaged_rank_max c sorted F B 0]
    change (∑ i:Fin 19, ((19-1-i.val).choose 0:ℝ)*y i)/(Nat.choose 19 1:ℝ)=_
    exact rank_weights_19_1 y
  have v1:v 1=(1/19:ℝ)*(y 0) + (1/19:ℝ)*(y 1) + (1/19:ℝ)*(y 2) + (1/19:ℝ)*(y 3) + (1/19:ℝ)*(y 4) + (1/19:ℝ)*(y 5) + (1/19:ℝ)*(y 6) + (1/19:ℝ)*(y 7) + (1/19:ℝ)*(y 8) + (1/19:ℝ)*(y 9) + (1/19:ℝ)*(y 10) + (1/19:ℝ)*(y 11) + (1/19:ℝ)*(y 12) + (1/19:ℝ)*(y 13) + (1/19:ℝ)*(y 14) + (1/19:ℝ)*(y 15) + (1/19:ℝ)*(y 16) + (1/19:ℝ)*(y 17) + (1/19:ℝ)*(y 18):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 0 (by simp)
    change v 1=subsetAvg univ 1 (fun T=>F (top c T)-B)+v 0 at H
    linarith only [H,w1,v0]
  have w2:subsetAvg (univ:Finset (Fin 19)) 2 (fun T=>F (top c T)-B)=(2/19:ℝ)*(y 0) + (17/171:ℝ)*(y 1) + (16/171:ℝ)*(y 2) + (5/57:ℝ)*(y 3) + (14/171:ℝ)*(y 4) + (13/171:ℝ)*(y 5) + (4/57:ℝ)*(y 6) + (11/171:ℝ)*(y 7) + (10/171:ℝ)*(y 8) + (1/19:ℝ)*(y 9) + (8/171:ℝ)*(y 10) + (7/171:ℝ)*(y 11) + (2/57:ℝ)*(y 12) + (5/171:ℝ)*(y 13) + (4/171:ℝ)*(y 14) + (1/57:ℝ)*(y 15) + (2/171:ℝ)*(y 16) + (1/171:ℝ)*(y 17):=by
    rw [averaged_rank_max c sorted F B 1]
    change (∑ i:Fin 19, ((19-1-i.val).choose 1:ℝ)*y i)/(Nat.choose 19 2:ℝ)=_
    exact rank_weights_19_2 y
  have v2:v 2=(3/19:ℝ)*(y 0) + (26/171:ℝ)*(y 1) + (25/171:ℝ)*(y 2) + (8/57:ℝ)*(y 3) + (23/171:ℝ)*(y 4) + (22/171:ℝ)*(y 5) + (7/57:ℝ)*(y 6) + (20/171:ℝ)*(y 7) + (1/9:ℝ)*(y 8) + (2/19:ℝ)*(y 9) + (17/171:ℝ)*(y 10) + (16/171:ℝ)*(y 11) + (5/57:ℝ)*(y 12) + (14/171:ℝ)*(y 13) + (13/171:ℝ)*(y 14) + (4/57:ℝ)*(y 15) + (11/171:ℝ)*(y 16) + (10/171:ℝ)*(y 17) + (1/19:ℝ)*(y 18):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 1 (by simp)
    change v 2=subsetAvg univ 2 (fun T=>F (top c T)-B)+v 1 at H
    linarith only [H,w2,v1]
  have w3:subsetAvg (univ:Finset (Fin 19)) 3 (fun T=>F (top c T)-B)=(3/19:ℝ)*(y 0) + (8/57:ℝ)*(y 1) + (40/323:ℝ)*(y 2) + (35/323:ℝ)*(y 3) + (91/969:ℝ)*(y 4) + (26/323:ℝ)*(y 5) + (22/323:ℝ)*(y 6) + (55/969:ℝ)*(y 7) + (15/323:ℝ)*(y 8) + (12/323:ℝ)*(y 9) + (28/969:ℝ)*(y 10) + (7/323:ℝ)*(y 11) + (5/323:ℝ)*(y 12) + (10/969:ℝ)*(y 13) + (2/323:ℝ)*(y 14) + (1/323:ℝ)*(y 15) + (1/969:ℝ)*(y 16):=by
    rw [averaged_rank_max c sorted F B 2]
    change (∑ i:Fin 19, ((19-1-i.val).choose 2:ℝ)*y i)/(Nat.choose 19 3:ℝ)=_
    exact rank_weights_19_3 y
  have v3:v 3=(6/19:ℝ)*(y 0) + (50/171:ℝ)*(y 1) + (785/2907:ℝ)*(y 2) + (241/969:ℝ)*(y 3) + (664/2907:ℝ)*(y 4) + (32/153:ℝ)*(y 5) + (185/969:ℝ)*(y 6) + (505/2907:ℝ)*(y 7) + (458/2907:ℝ)*(y 8) + (46/323:ℝ)*(y 9) + (373/2907:ℝ)*(y 10) + (335/2907:ℝ)*(y 11) + (100/969:ℝ)*(y 12) + (268/2907:ℝ)*(y 13) + (239/2907:ℝ)*(y 14) + (71/969:ℝ)*(y 15) + (10/153:ℝ)*(y 16) + (10/171:ℝ)*(y 17) + (1/19:ℝ)*(y 18):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 2 (by simp)
    change v 3=subsetAvg univ 3 (fun T=>F (top c T)-B)+v 2 at H
    linarith only [H,w3,v2]
  have w4:subsetAvg (univ:Finset (Fin 19)) 4 (fun T=>F (top c T)-B)=(4/19:ℝ)*(y 0) + (10/57:ℝ)*(y 1) + (140/969:ℝ)*(y 2) + (455/3876:ℝ)*(y 3) + (91/969:ℝ)*(y 4) + (143/1938:ℝ)*(y 5) + (55/969:ℝ)*(y 6) + (55/1292:ℝ)*(y 7) + (10/323:ℝ)*(y 8) + (7/323:ℝ)*(y 9) + (14/969:ℝ)*(y 10) + (35/3876:ℝ)*(y 11) + (5/969:ℝ)*(y 12) + (5/1938:ℝ)*(y 13) + (1/969:ℝ)*(y 14) + (1/3876:ℝ)*(y 15):=by
    rw [averaged_rank_max c sorted F B 3]
    change (∑ i:Fin 19, ((19-1-i.val).choose 3:ℝ)*y i)/(Nat.choose 19 4:ℝ)=_
    exact rank_weights_19_4 y
  have v4:v 4=(10/19:ℝ)*(y 0) + (80/171:ℝ)*(y 1) + (1205/2907:ℝ)*(y 2) + (473/1292:ℝ)*(y 3) + (937/2907:ℝ)*(y 4) + (1645/5814:ℝ)*(y 5) + (80/323:ℝ)*(y 6) + (2515/11628:ℝ)*(y 7) + (548/2907:ℝ)*(y 8) + (53/323:ℝ)*(y 9) + (415/2907:ℝ)*(y 10) + (85/684:ℝ)*(y 11) + (35/323:ℝ)*(y 12) + (29/306:ℝ)*(y 13) + (242/2907:ℝ)*(y 14) + (5/68:ℝ)*(y 15) + (10/153:ℝ)*(y 16) + (10/171:ℝ)*(y 17) + (1/19:ℝ)*(y 18):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 3 (by simp)
    change v 4=subsetAvg univ 4 (fun T=>F (top c T)-B)+v 3 at H
    linarith only [H,w4,v3]
  have w5:subsetAvg (univ:Finset (Fin 19)) 5 (fun T=>F (top c T)-B)=(5/19:ℝ)*(y 0) + (35/171:ℝ)*(y 1) + (455/2907:ℝ)*(y 2) + (455/3876:ℝ)*(y 3) + (1001/11628:ℝ)*(y 4) + (715/11628:ℝ)*(y 5) + (55/1292:ℝ)*(y 6) + (55/1938:ℝ)*(y 7) + (35/1938:ℝ)*(y 8) + (7/646:ℝ)*(y 9) + (35/5814:ℝ)*(y 10) + (35/11628:ℝ)*(y 11) + (5/3876:ℝ)*(y 12) + (5/11628:ℝ)*(y 13) + (1/11628:ℝ)*(y 14):=by
    rw [averaged_rank_max c sorted F B 4]
    change (∑ i:Fin 19, ((19-1-i.val).choose 4:ℝ)*y i)/(Nat.choose 19 5:ℝ)=_
    exact rank_weights_19_5 y
  have v5:v 5=(15/19:ℝ)*(y 0) + (115/171:ℝ)*(y 1) + (1660/2907:ℝ)*(y 2) + (937/1938:ℝ)*(y 3) + (1583/3876:ℝ)*(y 4) + (445/1292:ℝ)*(y 5) + (375/1292:ℝ)*(y 6) + (2845/11628:ℝ)*(y 7) + (1201/5814:ℝ)*(y 8) + (113/646:ℝ)*(y 9) + (865/5814:ℝ)*(y 10) + (370/2907:ℝ)*(y 11) + (25/228:ℝ)*(y 12) + (123/1292:ℝ)*(y 13) + (1/12:ℝ)*(y 14) + (5/68:ℝ)*(y 15) + (10/153:ℝ)*(y 16) + (10/171:ℝ)*(y 17) + (1/19:ℝ)*(y 18):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 4 (by simp)
    change v 5=subsetAvg univ 5 (fun T=>F (top c T)-B)+v 4 at H
    linarith only [H,w5,v4]
  have w6:subsetAvg (univ:Finset (Fin 19)) 6 (fun T=>F (top c T)-B)=(6/19:ℝ)*(y 0) + (13/57:ℝ)*(y 1) + (52/323:ℝ)*(y 2) + (143/1292:ℝ)*(y 3) + (143/1938:ℝ)*(y 4) + (429/9044:ℝ)*(y 5) + (66/2261:ℝ)*(y 6) + (11/646:ℝ)*(y 7) + (3/323:ℝ)*(y 8) + (3/646:ℝ)*(y 9) + (2/969:ℝ)*(y 10) + (1/1292:ℝ)*(y 11) + (1/4522:ℝ)*(y 12) + (1/27132:ℝ)*(y 13):=by
    rw [averaged_rank_max c sorted F B 5]
    change (∑ i:Fin 19, ((19-1-i.val).choose 5:ℝ)*y i)/(Nat.choose 19 6:ℝ)=_
    exact rank_weights_19_6 y
  have v6:v 6=(21/19:ℝ)*(y 0) + (154/171:ℝ)*(y 1) + (112/153:ℝ)*(y 2) + (2303/3876:ℝ)*(y 3) + (623/1292:ℝ)*(y 4) + (886/2261:ℝ)*(y 5) + (2889/9044:ℝ)*(y 6) + (179/684:ℝ)*(y 7) + (1255/5814:ℝ)*(y 8) + (58/323:ℝ)*(y 9) + (877/5814:ℝ)*(y 10) + (1489/11628:ℝ)*(y 11) + (2981/27132:ℝ)*(y 12) + (2/21:ℝ)*(y 13) + (1/12:ℝ)*(y 14) + (5/68:ℝ)*(y 15) + (10/153:ℝ)*(y 16) + (10/171:ℝ)*(y 17) + (1/19:ℝ)*(y 18):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 5 (by simp)
    change v 6=subsetAvg univ 6 (fun T=>F (top c T)-B)+v 5 at H
    linarith only [H,w6,v5]
  have w7:subsetAvg (univ:Finset (Fin 19)) 7 (fun T=>F (top c T)-B)=(7/19:ℝ)*(y 0) + (14/57:ℝ)*(y 1) + (154/969:ℝ)*(y 2) + (385/3876:ℝ)*(y 3) + (77/1292:ℝ)*(y 4) + (11/323:ℝ)*(y 5) + (77/4199:ℝ)*(y 6) + (77/8398:ℝ)*(y 7) + (35/8398:ℝ)*(y 8) + (7/4199:ℝ)*(y 9) + (7/12597:ℝ)*(y 10) + (7/50388:ℝ)*(y 11) + (1/50388:ℝ)*(y 12):=by
    rw [averaged_rank_max c sorted F B 6]
    change (∑ i:Fin 19, ((19-1-i.val).choose 6:ℝ)*y i)/(Nat.choose 19 7:ℝ)=_
    exact rank_weights_19_7 y
  have v7:v 7=(28/19:ℝ)*(y 0) + (196/171:ℝ)*(y 1) + (2590/2907:ℝ)*(y 2) + (224/323:ℝ)*(y 3) + (175/323:ℝ)*(y 4) + (963/2261:ℝ)*(y 5) + (39713/117572:ℝ)*(y 6) + (2155/7956:ℝ)*(y 7) + (8315/37791:ℝ)*(y 8) + (761/4199:ℝ)*(y 9) + (11443/75582:ℝ)*(y 10) + (9689/75582:ℝ)*(y 11) + (10/91:ℝ)*(y 12) + (2/21:ℝ)*(y 13) + (1/12:ℝ)*(y 14) + (5/68:ℝ)*(y 15) + (10/153:ℝ)*(y 16) + (10/171:ℝ)*(y 17) + (1/19:ℝ)*(y 18):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 6 (by simp)
    change v 7=subsetAvg univ 7 (fun T=>F (top c T)-B)+v 6 at H
    linarith only [H,w7,v6]
  have w8:subsetAvg (univ:Finset (Fin 19)) 8 (fun T=>F (top c T)-B)=(8/19:ℝ)*(y 0) + (44/171:ℝ)*(y 1) + (440/2907:ℝ)*(y 2) + (55/646:ℝ)*(y 3) + (44/969:ℝ)*(y 4) + (22/969:ℝ)*(y 5) + (44/4199:ℝ)*(y 6) + (55/12597:ℝ)*(y 7) + (20/12597:ℝ)*(y 8) + (2/4199:ℝ)*(y 9) + (4/37791:ℝ)*(y 10) + (1/75582:ℝ)*(y 11):=by
    rw [averaged_rank_max c sorted F B 7]
    change (∑ i:Fin 19, ((19-1-i.val).choose 7:ℝ)*y i)/(Nat.choose 19 8:ℝ)=_
    exact rank_weights_19_8 y
  have v8:v 8=(36/19:ℝ)*(y 0) + (80/57:ℝ)*(y 1) + (1010/969:ℝ)*(y 2) + (503/646:ℝ)*(y 3) + (569/969:ℝ)*(y 4) + (179/399:ℝ)*(y 5) + (2155/6188:ℝ)*(y 6) + (41605/151164:ℝ)*(y 7) + (8375/37791:ℝ)*(y 8) + (763/4199:ℝ)*(y 9) + (3817/25194:ℝ)*(y 10) + (5/39:ℝ)*(y 11) + (10/91:ℝ)*(y 12) + (2/21:ℝ)*(y 13) + (1/12:ℝ)*(y 14) + (5/68:ℝ)*(y 15) + (10/153:ℝ)*(y 16) + (10/171:ℝ)*(y 17) + (1/19:ℝ)*(y 18):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 7 (by simp)
    change v 8=subsetAvg univ 8 (fun T=>F (top c T)-B)+v 7 at H
    linarith only [H,w8,v7]
  have w9:subsetAvg (univ:Finset (Fin 19)) 9 (fun T=>F (top c T)-B)=(9/19:ℝ)*(y 0) + (5/19:ℝ)*(y 1) + (45/323:ℝ)*(y 2) + (45/646:ℝ)*(y 3) + (21/646:ℝ)*(y 4) + (9/646:ℝ)*(y 5) + (45/8398:ℝ)*(y 6) + (15/8398:ℝ)*(y 7) + (45/92378:ℝ)*(y 8) + (9/92378:ℝ)*(y 9) + (1/92378:ℝ)*(y 10):=by
    rw [averaged_rank_max c sorted F B 8]
    change (∑ i:Fin 19, ((19-1-i.val).choose 8:ℝ)*y i)/(Nat.choose 19 9:ℝ)=_
    exact rank_weights_19_9 y
  have v9:v 9=(45/19:ℝ)*(y 0) + (5/3:ℝ)*(y 1) + (1145/969:ℝ)*(y 2) + (274/323:ℝ)*(y 3) + (1201/1938:ℝ)*(y 4) + (6275/13566:ℝ)*(y 5) + (41575/117572:ℝ)*(y 6) + (41875/151164:ℝ)*(y 7) + (184655/831402:ℝ)*(y 8) + (16795/92378:ℝ)*(y 9) + (5/33:ℝ)*(y 10) + (5/39:ℝ)*(y 11) + (10/91:ℝ)*(y 12) + (2/21:ℝ)*(y 13) + (1/12:ℝ)*(y 14) + (5/68:ℝ)*(y 15) + (10/153:ℝ)*(y 16) + (10/171:ℝ)*(y 17) + (1/19:ℝ)*(y 18):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 8 (by simp)
    change v 9=subsetAvg univ 9 (fun T=>F (top c T)-B)+v 8 at H
    linarith only [H,w9,v8]
  have w10:subsetAvg (univ:Finset (Fin 19)) 10 (fun T=>F (top c T)-B)=(10/19:ℝ)*(y 0) + (5/19:ℝ)*(y 1) + (40/323:ℝ)*(y 2) + (35/646:ℝ)*(y 3) + (7/323:ℝ)*(y 4) + (5/646:ℝ)*(y 5) + (10/4199:ℝ)*(y 6) + (5/8398:ℝ)*(y 7) + (5/46189:ℝ)*(y 8) + (1/92378:ℝ)*(y 9):=by
    rw [averaged_rank_max c sorted F B 9]
    change (∑ i:Fin 19, ((19-1-i.val).choose 9:ℝ)*y i)/(Nat.choose 19 10:ℝ)=_
    exact rank_weights_19_10 y
  have v10:v 10=(55/19:ℝ)*(y 0) + (110/57:ℝ)*(y 1) + (1265/969:ℝ)*(y 2) + (583/646:ℝ)*(y 3) + (1243/1938:ℝ)*(y 4) + (3190/6783:ℝ)*(y 5) + (41855/117572:ℝ)*(y 6) + (41965/151164:ℝ)*(y 7) + (16795/75582:ℝ)*(y 8) + (2/11:ℝ)*(y 9) + (5/33:ℝ)*(y 10) + (5/39:ℝ)*(y 11) + (10/91:ℝ)*(y 12) + (2/21:ℝ)*(y 13) + (1/12:ℝ)*(y 14) + (5/68:ℝ)*(y 15) + (10/153:ℝ)*(y 16) + (10/171:ℝ)*(y 17) + (1/19:ℝ)*(y 18):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 9 (by simp)
    change v 10=subsetAvg univ 10 (fun T=>F (top c T)-B)+v 9 at H
    linarith only [H,w10,v9]
  have w11:subsetAvg (univ:Finset (Fin 19)) 11 (fun T=>F (top c T)-B)=(11/19:ℝ)*(y 0) + (44/171:ℝ)*(y 1) + (308/2907:ℝ)*(y 2) + (77/1938:ℝ)*(y 3) + (77/5814:ℝ)*(y 4) + (11/2907:ℝ)*(y 5) + (11/12597:ℝ)*(y 6) + (11/75582:ℝ)*(y 7) + (1/75582:ℝ)*(y 8):=by
    rw [averaged_rank_max c sorted F B 10]
    change (∑ i:Fin 19, ((19-1-i.val).choose 10:ℝ)*y i)/(Nat.choose 19 11:ℝ)=_
    exact rank_weights_19_11 y
  have v11:v 11=(66/19:ℝ)*(y 0) + (374/171:ℝ)*(y 1) + (4103/2907:ℝ)*(y 2) + (913/969:ℝ)*(y 3) + (1903/2907:ℝ)*(y 4) + (9647/20349:ℝ)*(y 5) + (125873/352716:ℝ)*(y 6) + (41987/151164:ℝ)*(y 7) + (2/9:ℝ)*(y 8) + (2/11:ℝ)*(y 9) + (5/33:ℝ)*(y 10) + (5/39:ℝ)*(y 11) + (10/91:ℝ)*(y 12) + (2/21:ℝ)*(y 13) + (1/12:ℝ)*(y 14) + (5/68:ℝ)*(y 15) + (10/153:ℝ)*(y 16) + (10/171:ℝ)*(y 17) + (1/19:ℝ)*(y 18):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 10 (by simp)
    change v 11=subsetAvg univ 11 (fun T=>F (top c T)-B)+v 10 at H
    linarith only [H,w11,v10]
  have w12:subsetAvg (univ:Finset (Fin 19)) 12 (fun T=>F (top c T)-B)=(12/19:ℝ)*(y 0) + (14/57:ℝ)*(y 1) + (28/323:ℝ)*(y 2) + (35/1292:ℝ)*(y 3) + (7/969:ℝ)*(y 4) + (1/646:ℝ)*(y 5) + (1/4199:ℝ)*(y 6) + (1/50388:ℝ)*(y 7):=by
    rw [averaged_rank_max c sorted F B 11]
    change (∑ i:Fin 19, ((19-1-i.val).choose 11:ℝ)*y i)/(Nat.choose 19 12:ℝ)=_
    exact rank_weights_19_12 y
  have v12:v 12=(78/19:ℝ)*(y 0) + (416/171:ℝ)*(y 1) + (4355/2907:ℝ)*(y 2) + (221/228:ℝ)*(y 3) + (1924/2907:ℝ)*(y 4) + (19357/40698:ℝ)*(y 5) + (9689/27132:ℝ)*(y 6) + (5/18:ℝ)*(y 7) + (2/9:ℝ)*(y 8) + (2/11:ℝ)*(y 9) + (5/33:ℝ)*(y 10) + (5/39:ℝ)*(y 11) + (10/91:ℝ)*(y 12) + (2/21:ℝ)*(y 13) + (1/12:ℝ)*(y 14) + (5/68:ℝ)*(y 15) + (10/153:ℝ)*(y 16) + (10/171:ℝ)*(y 17) + (1/19:ℝ)*(y 18):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 11 (by simp)
    change v 12=subsetAvg univ 12 (fun T=>F (top c T)-B)+v 11 at H
    linarith only [H,w12,v11]
  have w13:subsetAvg (univ:Finset (Fin 19)) 13 (fun T=>F (top c T)-B)=(13/19:ℝ)*(y 0) + (13/57:ℝ)*(y 1) + (65/969:ℝ)*(y 2) + (65/3876:ℝ)*(y 3) + (13/3876:ℝ)*(y 4) + (13/27132:ℝ)*(y 5) + (1/27132:ℝ)*(y 6):=by
    rw [averaged_rank_max c sorted F B 12]
    change (∑ i:Fin 19, ((19-1-i.val).choose 12:ℝ)*y i)/(Nat.choose 19 13:ℝ)=_
    exact rank_weights_19_13 y
  have v13:v 13=(91/19:ℝ)*(y 0) + (455/171:ℝ)*(y 1) + (4550/2907:ℝ)*(y 2) + (637/646:ℝ)*(y 3) + (455/684:ℝ)*(y 4) + (38753/81396:ℝ)*(y 5) + (5/14:ℝ)*(y 6) + (5/18:ℝ)*(y 7) + (2/9:ℝ)*(y 8) + (2/11:ℝ)*(y 9) + (5/33:ℝ)*(y 10) + (5/39:ℝ)*(y 11) + (10/91:ℝ)*(y 12) + (2/21:ℝ)*(y 13) + (1/12:ℝ)*(y 14) + (5/68:ℝ)*(y 15) + (10/153:ℝ)*(y 16) + (10/171:ℝ)*(y 17) + (1/19:ℝ)*(y 18):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 12 (by simp)
    change v 13=subsetAvg univ 13 (fun T=>F (top c T)-B)+v 12 at H
    linarith only [H,w13,v12]
  have w14:subsetAvg (univ:Finset (Fin 19)) 14 (fun T=>F (top c T)-B)=(14/19:ℝ)*(y 0) + (35/171:ℝ)*(y 1) + (140/2907:ℝ)*(y 2) + (35/3876:ℝ)*(y 3) + (7/5814:ℝ)*(y 4) + (1/11628:ℝ)*(y 5):=by
    rw [averaged_rank_max c sorted F B 13]
    change (∑ i:Fin 19, ((19-1-i.val).choose 13:ℝ)*y i)/(Nat.choose 19 14:ℝ)=_
    exact rank_weights_19_14 y
  have v14:v 14=(105/19:ℝ)*(y 0) + (490/171:ℝ)*(y 1) + (4690/2907:ℝ)*(y 2) + (203/204:ℝ)*(y 3) + (861/1292:ℝ)*(y 4) + (10/21:ℝ)*(y 5) + (5/14:ℝ)*(y 6) + (5/18:ℝ)*(y 7) + (2/9:ℝ)*(y 8) + (2/11:ℝ)*(y 9) + (5/33:ℝ)*(y 10) + (5/39:ℝ)*(y 11) + (10/91:ℝ)*(y 12) + (2/21:ℝ)*(y 13) + (1/12:ℝ)*(y 14) + (5/68:ℝ)*(y 15) + (10/153:ℝ)*(y 16) + (10/171:ℝ)*(y 17) + (1/19:ℝ)*(y 18):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 13 (by simp)
    change v 14=subsetAvg univ 14 (fun T=>F (top c T)-B)+v 13 at H
    linarith only [H,w14,v13]
  have w15:subsetAvg (univ:Finset (Fin 19)) 15 (fun T=>F (top c T)-B)=(15/19:ℝ)*(y 0) + (10/57:ℝ)*(y 1) + (10/323:ℝ)*(y 2) + (5/1292:ℝ)*(y 3) + (1/3876:ℝ)*(y 4):=by
    rw [averaged_rank_max c sorted F B 14]
    change (∑ i:Fin 19, ((19-1-i.val).choose 14:ℝ)*y i)/(Nat.choose 19 15:ℝ)=_
    exact rank_weights_19_15 y
  have v15:v 15=(120/19:ℝ)*(y 0) + (520/171:ℝ)*(y 1) + (4780/2907:ℝ)*(y 2) + (968/969:ℝ)*(y 3) + (2/3:ℝ)*(y 4) + (10/21:ℝ)*(y 5) + (5/14:ℝ)*(y 6) + (5/18:ℝ)*(y 7) + (2/9:ℝ)*(y 8) + (2/11:ℝ)*(y 9) + (5/33:ℝ)*(y 10) + (5/39:ℝ)*(y 11) + (10/91:ℝ)*(y 12) + (2/21:ℝ)*(y 13) + (1/12:ℝ)*(y 14) + (5/68:ℝ)*(y 15) + (10/153:ℝ)*(y 16) + (10/171:ℝ)*(y 17) + (1/19:ℝ)*(y 18):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 14 (by simp)
    change v 15=subsetAvg univ 15 (fun T=>F (top c T)-B)+v 14 at H
    linarith only [H,w15,v14]
  have w16:subsetAvg (univ:Finset (Fin 19)) 16 (fun T=>F (top c T)-B)=(16/19:ℝ)*(y 0) + (8/57:ℝ)*(y 1) + (16/969:ℝ)*(y 2) + (1/969:ℝ)*(y 3):=by
    rw [averaged_rank_max c sorted F B 15]
    change (∑ i:Fin 19, ((19-1-i.val).choose 15:ℝ)*y i)/(Nat.choose 19 16:ℝ)=_
    exact rank_weights_19_16 y
  have v16:v 16=(136/19:ℝ)*(y 0) + (544/171:ℝ)*(y 1) + (284/171:ℝ)*(y 2) + (y 3) + (2/3:ℝ)*(y 4) + (10/21:ℝ)*(y 5) + (5/14:ℝ)*(y 6) + (5/18:ℝ)*(y 7) + (2/9:ℝ)*(y 8) + (2/11:ℝ)*(y 9) + (5/33:ℝ)*(y 10) + (5/39:ℝ)*(y 11) + (10/91:ℝ)*(y 12) + (2/21:ℝ)*(y 13) + (1/12:ℝ)*(y 14) + (5/68:ℝ)*(y 15) + (10/153:ℝ)*(y 16) + (10/171:ℝ)*(y 17) + (1/19:ℝ)*(y 18):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 15 (by simp)
    change v 16=subsetAvg univ 16 (fun T=>F (top c T)-B)+v 15 at H
    linarith only [H,w16,v15]
  have w17:subsetAvg (univ:Finset (Fin 19)) 17 (fun T=>F (top c T)-B)=(17/19:ℝ)*(y 0) + (17/171:ℝ)*(y 1) + (1/171:ℝ)*(y 2):=by
    rw [averaged_rank_max c sorted F B 16]
    change (∑ i:Fin 19, ((19-1-i.val).choose 16:ℝ)*y i)/(Nat.choose 19 17:ℝ)=_
    exact rank_weights_19_17 y
  have v17:v 17=(153/19:ℝ)*(y 0) + (187/57:ℝ)*(y 1) + (5/3:ℝ)*(y 2) + (y 3) + (2/3:ℝ)*(y 4) + (10/21:ℝ)*(y 5) + (5/14:ℝ)*(y 6) + (5/18:ℝ)*(y 7) + (2/9:ℝ)*(y 8) + (2/11:ℝ)*(y 9) + (5/33:ℝ)*(y 10) + (5/39:ℝ)*(y 11) + (10/91:ℝ)*(y 12) + (2/21:ℝ)*(y 13) + (1/12:ℝ)*(y 14) + (5/68:ℝ)*(y 15) + (10/153:ℝ)*(y 16) + (10/171:ℝ)*(y 17) + (1/19:ℝ)*(y 18):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 16 (by simp)
    change v 17=subsetAvg univ 17 (fun T=>F (top c T)-B)+v 16 at H
    linarith only [H,w17,v16]
  have w18:subsetAvg (univ:Finset (Fin 19)) 18 (fun T=>F (top c T)-B)=(18/19:ℝ)*(y 0) + (1/19:ℝ)*(y 1):=by
    rw [averaged_rank_max c sorted F B 17]
    change (∑ i:Fin 19, ((19-1-i.val).choose 17:ℝ)*y i)/(Nat.choose 19 18:ℝ)=_
    exact rank_weights_19_18 y
  have v18:v 18=9*(y 0) + (10/3:ℝ)*(y 1) + (5/3:ℝ)*(y 2) + (y 3) + (2/3:ℝ)*(y 4) + (10/21:ℝ)*(y 5) + (5/14:ℝ)*(y 6) + (5/18:ℝ)*(y 7) + (2/9:ℝ)*(y 8) + (2/11:ℝ)*(y 9) + (5/33:ℝ)*(y 10) + (5/39:ℝ)*(y 11) + (10/91:ℝ)*(y 12) + (2/21:ℝ)*(y 13) + (1/12:ℝ)*(y 14) + (5/68:ℝ)*(y 15) + (10/153:ℝ)*(y 16) + (10/171:ℝ)*(y 17) + (1/19:ℝ)*(y 18):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 17 (by simp)
    change v 18=subsetAvg univ 18 (fun T=>F (top c T)-B)+v 17 at H
    linarith only [H,w18,v17]
  have w19:subsetAvg (univ:Finset (Fin 19)) 19 (fun T=>F (top c T)-B)=(y 0):=by
    rw [averaged_rank_max c sorted F B 18]
    change (∑ i:Fin 19, ((19-1-i.val).choose 18:ℝ)*y i)/(Nat.choose 19 19:ℝ)=_
    exact rank_weights_19_19 y
  have v19:v 19=10*(y 0) + (10/3:ℝ)*(y 1) + (5/3:ℝ)*(y 2) + (y 3) + (2/3:ℝ)*(y 4) + (10/21:ℝ)*(y 5) + (5/14:ℝ)*(y 6) + (5/18:ℝ)*(y 7) + (2/9:ℝ)*(y 8) + (2/11:ℝ)*(y 9) + (5/33:ℝ)*(y 10) + (5/39:ℝ)*(y 11) + (10/91:ℝ)*(y 12) + (2/21:ℝ)*(y 13) + (1/12:ℝ)*(y 14) + (5/68:ℝ)*(y 15) + (10/153:ℝ)*(y 16) + (10/171:ℝ)*(y 17) + (1/19:ℝ)*(y 18):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 18 (by simp)
    change v 19=subsetAvg univ 19 (fun T=>F (top c T)-B)+v 18 at H
    linarith only [H,w19,v18]
  have row0:-1*(F 0) + (x 0) + (y 0)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 0))]
  have row6:-1*(y 0) + (y 1)≤0:=by
    have Q:(c 1:ℝ)≤c 0:=by exact_mod_cast sorted (by decide : (0:Fin 19)≤1)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row10:-1*(F B) + 3*(x 1) + 2*(y 1)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 1)) (bounds 1 (mem_univ _)) muB (act 1)).2.2.2]
  have row12:(x 1) + -1*(x 2)≤0:=by
    have Q:(c 2:ℝ)≤c 1:=by exact_mod_cast sorted (by decide : (1:Fin 19)≤2)
    dsimp [x,deficit]
    linarith only [max_le_max_right (F 0) Q]
  have row14:-1*(F 0) + (x 2) + (y 2)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 2))]
  have row17:-1*(F B) + 3*(x 2) + 2*(y 2)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 2)) (bounds 2 (mem_univ _)) muB (act 2)).2.2.2]
  have row20:-1*(y 2) + (y 3)≤0:=by
    have Q:(c 3:ℝ)≤c 2:=by exact_mod_cast sorted (by decide : (2:Fin 19)≤3)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row24:-1*(F B) + 3*(x 3) + 2*(y 3)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 3)) (bounds 3 (mem_univ _)) muB (act 3)).2.2.2]
  have row26:(x 3) + -1*(x 4)≤0:=by
    have Q:(c 4:ℝ)≤c 3:=by exact_mod_cast sorted (by decide : (3:Fin 19)≤4)
    dsimp [x,deficit]
    linarith only [max_le_max_right (F 0) Q]
  have row28:-1*(F 0) + (x 4) + (y 4)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 4))]
  have row34:-1*(y 4) + (y 5)≤0:=by
    have Q:(c 5:ℝ)≤c 4:=by exact_mod_cast sorted (by decide : (4:Fin 19)≤5)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row38:-1*(F B) + 3*(x 5) + 2*(y 5)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 5)) (bounds 5 (mem_univ _)) muB (act 5)).2.2.2]
  have row41:-1*(y 5) + (y 6)≤0:=by
    have Q:(c 6:ℝ)≤c 5:=by exact_mod_cast sorted (by decide : (5:Fin 19)≤6)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row45:-1*(F B) + 3*(x 6) + 2*(y 6)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 6)) (bounds 6 (mem_univ _)) muB (act 6)).2.2.2]
  have row49:-1*(F 0) + (x 7) + (y 7)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 7))]
  have row52:-1*(F B) + 3*(x 7) + 2*(y 7)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 7)) (bounds 7 (mem_univ _)) muB (act 7)).2.2.2]
  have row56:-1*(F 0) + (x 8) + (y 8)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 8))]
  have row59:-1*(F B) + 3*(x 8) + 2*(y 8)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 8)) (bounds 8 (mem_univ _)) muB (act 8)).2.2.2]
  have row64:-1*B + (F 0) + (x 9)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 9:ℝ)]
  have row66:-1*(F B) + 3*(x 9) + 2*(y 9)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 9)) (bounds 9 (mem_univ _)) muB (act 9)).2.2.2]
  have row71:-1*B + (F 0) + (x 10)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 10:ℝ)]
  have row73:-1*(F B) + 3*(x 10) + 2*(y 10)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 10)) (bounds 10 (mem_univ _)) muB (act 10)).2.2.2]
  have row78:-1*B + (F 0) + (x 11)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 11:ℝ)]
  have row80:-1*(F B) + 3*(x 11) + 2*(y 11)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 11)) (bounds 11 (mem_univ _)) muB (act 11)).2.2.2]
  have row85:-1*B + (F 0) + (x 12)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 12:ℝ)]
  have row87:-1*(F B) + 3*(x 12) + 2*(y 12)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 12)) (bounds 12 (mem_univ _)) muB (act 12)).2.2.2]
  have row92:-1*B + (F 0) + (x 13)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 13:ℝ)]
  have row94:-1*(F B) + 3*(x 13) + 2*(y 13)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 13)) (bounds 13 (mem_univ _)) muB (act 13)).2.2.2]
  have row99:-1*B + (F 0) + (x 14)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 14:ℝ)]
  have row101:-1*(F B) + 3*(x 14) + 2*(y 14)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 14)) (bounds 14 (mem_univ _)) muB (act 14)).2.2.2]
  have row106:-1*B + (F 0) + (x 15)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 15:ℝ)]
  have row108:-1*(F B) + 3*(x 15) + 2*(y 15)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 15)) (bounds 15 (mem_univ _)) muB (act 15)).2.2.2]
  have row113:-1*B + (F 0) + (x 16)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 16:ℝ)]
  have row115:-1*(F B) + 3*(x 16) + 2*(y 16)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 16)) (bounds 16 (mem_univ _)) muB (act 16)).2.2.2]
  have row120:-1*B + (F 0) + (x 17)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 17:ℝ)]
  have row122:-1*(F B) + 3*(x 17) + 2*(y 17)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 17)) (bounds 17 (mem_univ _)) muB (act 17)).2.2.2]
  have row127:-1*B + (F 0) + (x 18)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 18:ℝ)]
  have row128:-1*B + 2*(x 18) + (y 18)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 18)) (bounds 18 (mem_univ _)) muB (act 18)).2.2.1]
  have row129:-1*(F B) + 3*(x 18) + 2*(y 18)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 18)) (bounds 18 (mem_univ _)) muB (act 18)).2.2.2]
  have avgX:xAvg F B c univ=(1/19:ℝ)*(x 0) + (1/19:ℝ)*(x 1) + (1/19:ℝ)*(x 2) + (1/19:ℝ)*(x 3) + (1/19:ℝ)*(x 4) + (1/19:ℝ)*(x 5) + (1/19:ℝ)*(x 6) + (1/19:ℝ)*(x 7) + (1/19:ℝ)*(x 8) + (1/19:ℝ)*(x 9) + (1/19:ℝ)*(x 10) + (1/19:ℝ)*(x 11) + (1/19:ℝ)*(x 12) + (1/19:ℝ)*(x 13) + (1/19:ℝ)*(x 14) + (1/19:ℝ)*(x 15) + (1/19:ℝ)*(x 16) + (1/19:ℝ)*(x 17) + (1/19:ℝ)*(x 18):=by
    unfold xAvg average
    simp only [card_univ,Fintype.card_fin]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 19)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18}:Finset (Fin 19))),Finset.sum_insert (by decide : (1:Fin 19)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18}:Finset (Fin 19))),Finset.sum_insert (by decide : (2:Fin 19)∉({3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18}:Finset (Fin 19))),Finset.sum_insert (by decide : (3:Fin 19)∉({4,5,6,7,8,9,10,11,12,13,14,15,16,17,18}:Finset (Fin 19))),Finset.sum_insert (by decide : (4:Fin 19)∉({5,6,7,8,9,10,11,12,13,14,15,16,17,18}:Finset (Fin 19))),Finset.sum_insert (by decide : (5:Fin 19)∉({6,7,8,9,10,11,12,13,14,15,16,17,18}:Finset (Fin 19))),Finset.sum_insert (by decide : (6:Fin 19)∉({7,8,9,10,11,12,13,14,15,16,17,18}:Finset (Fin 19))),Finset.sum_insert (by decide : (7:Fin 19)∉({8,9,10,11,12,13,14,15,16,17,18}:Finset (Fin 19))),Finset.sum_insert (by decide : (8:Fin 19)∉({9,10,11,12,13,14,15,16,17,18}:Finset (Fin 19))),Finset.sum_insert (by decide : (9:Fin 19)∉({10,11,12,13,14,15,16,17,18}:Finset (Fin 19))),Finset.sum_insert (by decide : (10:Fin 19)∉({11,12,13,14,15,16,17,18}:Finset (Fin 19))),Finset.sum_insert (by decide : (11:Fin 19)∉({12,13,14,15,16,17,18}:Finset (Fin 19))),Finset.sum_insert (by decide : (12:Fin 19)∉({13,14,15,16,17,18}:Finset (Fin 19))),Finset.sum_insert (by decide : (13:Fin 19)∉({14,15,16,17,18}:Finset (Fin 19))),Finset.sum_insert (by decide : (14:Fin 19)∉({15,16,17,18}:Finset (Fin 19))),Finset.sum_insert (by decide : (15:Fin 19)∉({16,17,18}:Finset (Fin 19))),Finset.sum_insert (by decide : (16:Fin 19)∉({17,18}:Finset (Fin 19))),Finset.sum_insert (by decide : (17:Fin 19)∉({18}:Finset (Fin 19))),Finset.sum_singleton]
    norm_num [x] <;> ring
  have row132:(-1/19:ℝ)*(y 0) + (-1/19:ℝ)*(y 1) + (-1/19:ℝ)*(y 2) + (-1/19:ℝ)*(y 3) + (-1/19:ℝ)*(y 4) + (-1/19:ℝ)*(y 5) + (-1/19:ℝ)*(y 6) + (-1/19:ℝ)*(y 7) + (-1/19:ℝ)*(y 8) + (-1/19:ℝ)*(y 9) + (-1/19:ℝ)*(y 10) + (-1/19:ℝ)*(y 11) + (-1/19:ℝ)*(y 12) + (-1/19:ℝ)*(y 13) + (-1/19:ℝ)*(y 14) + (-1/19:ℝ)*(y 15) + (-1/19:ℝ)*(y 16) + (-1/19:ℝ)*(y 17) + (-1/19:ℝ)*(y 18) + (g 1)≤0:=by
    have A:=averaged_G_le_V M 1
    change g 1≤v 1 at A
    rw [v1] at A
    linarith only [A]
  have row134:(-3/19:ℝ)*(y 0) + (-26/171:ℝ)*(y 1) + (-25/171:ℝ)*(y 2) + (-8/57:ℝ)*(y 3) + (-23/171:ℝ)*(y 4) + (-22/171:ℝ)*(y 5) + (-7/57:ℝ)*(y 6) + (-20/171:ℝ)*(y 7) + (-1/9:ℝ)*(y 8) + (-2/19:ℝ)*(y 9) + (-17/171:ℝ)*(y 10) + (-16/171:ℝ)*(y 11) + (-5/57:ℝ)*(y 12) + (-14/171:ℝ)*(y 13) + (-13/171:ℝ)*(y 14) + (-4/57:ℝ)*(y 15) + (-11/171:ℝ)*(y 16) + (-10/171:ℝ)*(y 17) + (-1/19:ℝ)*(y 18) + (g 2)≤0:=by
    have A:=averaged_G_le_V M 2
    change g 2≤v 2 at A
    rw [v2] at A
    linarith only [A]
  have row136:(-6/19:ℝ)*(y 0) + (-50/171:ℝ)*(y 1) + (-785/2907:ℝ)*(y 2) + (-241/969:ℝ)*(y 3) + (-664/2907:ℝ)*(y 4) + (-32/153:ℝ)*(y 5) + (-185/969:ℝ)*(y 6) + (-505/2907:ℝ)*(y 7) + (-458/2907:ℝ)*(y 8) + (-46/323:ℝ)*(y 9) + (-373/2907:ℝ)*(y 10) + (-335/2907:ℝ)*(y 11) + (-100/969:ℝ)*(y 12) + (-268/2907:ℝ)*(y 13) + (-239/2907:ℝ)*(y 14) + (-71/969:ℝ)*(y 15) + (-10/153:ℝ)*(y 16) + (-10/171:ℝ)*(y 17) + (-1/19:ℝ)*(y 18) + (g 3)≤0:=by
    have A:=averaged_G_le_V M 3
    change g 3≤v 3 at A
    rw [v3] at A
    linarith only [A]
  have row138:(-10/19:ℝ)*(y 0) + (-80/171:ℝ)*(y 1) + (-1205/2907:ℝ)*(y 2) + (-473/1292:ℝ)*(y 3) + (-937/2907:ℝ)*(y 4) + (-1645/5814:ℝ)*(y 5) + (-80/323:ℝ)*(y 6) + (-2515/11628:ℝ)*(y 7) + (-548/2907:ℝ)*(y 8) + (-53/323:ℝ)*(y 9) + (-415/2907:ℝ)*(y 10) + (-85/684:ℝ)*(y 11) + (-35/323:ℝ)*(y 12) + (-29/306:ℝ)*(y 13) + (-242/2907:ℝ)*(y 14) + (-5/68:ℝ)*(y 15) + (-10/153:ℝ)*(y 16) + (-10/171:ℝ)*(y 17) + (-1/19:ℝ)*(y 18) + (g 4)≤0:=by
    have A:=averaged_G_le_V M 4
    change g 4≤v 4 at A
    rw [v4] at A
    linarith only [A]
  have row139:(-1/19:ℝ)*(x 0) + (-1/19:ℝ)*(x 1) + (-1/19:ℝ)*(x 2) + (-1/19:ℝ)*(x 3) + (-1/19:ℝ)*(x 4) + (-1/19:ℝ)*(x 5) + (-1/19:ℝ)*(x 6) + (-1/19:ℝ)*(x 7) + (-1/19:ℝ)*(x 8) + (-1/19:ℝ)*(x 9) + (-1/19:ℝ)*(x 10) + (-1/19:ℝ)*(x 11) + (-1/19:ℝ)*(x 12) + (-1/19:ℝ)*(x 13) + (-1/19:ℝ)*(x 14) + (-1/19:ℝ)*(x 15) + (-1/19:ℝ)*(x 16) + (-1/19:ℝ)*(x 17) + (-1/19:ℝ)*(x 18) + (g 5)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 5 (by decide) (by simp)
    change g 5≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row140:(-15/19:ℝ)*(y 0) + (-115/171:ℝ)*(y 1) + (-1660/2907:ℝ)*(y 2) + (-937/1938:ℝ)*(y 3) + (-1583/3876:ℝ)*(y 4) + (-445/1292:ℝ)*(y 5) + (-375/1292:ℝ)*(y 6) + (-2845/11628:ℝ)*(y 7) + (-1201/5814:ℝ)*(y 8) + (-113/646:ℝ)*(y 9) + (-865/5814:ℝ)*(y 10) + (-370/2907:ℝ)*(y 11) + (-25/228:ℝ)*(y 12) + (-123/1292:ℝ)*(y 13) + (-1/12:ℝ)*(y 14) + (-5/68:ℝ)*(y 15) + (-10/153:ℝ)*(y 16) + (-10/171:ℝ)*(y 17) + (-1/19:ℝ)*(y 18) + (g 5)≤0:=by
    have A:=averaged_G_le_V M 5
    change g 5≤v 5 at A
    rw [v5] at A
    linarith only [A]
  have row141:(-1/19:ℝ)*(x 0) + (-1/19:ℝ)*(x 1) + (-1/19:ℝ)*(x 2) + (-1/19:ℝ)*(x 3) + (-1/19:ℝ)*(x 4) + (-1/19:ℝ)*(x 5) + (-1/19:ℝ)*(x 6) + (-1/19:ℝ)*(x 7) + (-1/19:ℝ)*(x 8) + (-1/19:ℝ)*(x 9) + (-1/19:ℝ)*(x 10) + (-1/19:ℝ)*(x 11) + (-1/19:ℝ)*(x 12) + (-1/19:ℝ)*(x 13) + (-1/19:ℝ)*(x 14) + (-1/19:ℝ)*(x 15) + (-1/19:ℝ)*(x 16) + (-1/19:ℝ)*(x 17) + (-1/19:ℝ)*(x 18) + (g 6)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 6 (by decide) (by simp)
    change g 6≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row143:(-1/19:ℝ)*(x 0) + (-1/19:ℝ)*(x 1) + (-1/19:ℝ)*(x 2) + (-1/19:ℝ)*(x 3) + (-1/19:ℝ)*(x 4) + (-1/19:ℝ)*(x 5) + (-1/19:ℝ)*(x 6) + (-1/19:ℝ)*(x 7) + (-1/19:ℝ)*(x 8) + (-1/19:ℝ)*(x 9) + (-1/19:ℝ)*(x 10) + (-1/19:ℝ)*(x 11) + (-1/19:ℝ)*(x 12) + (-1/19:ℝ)*(x 13) + (-1/19:ℝ)*(x 14) + (-1/19:ℝ)*(x 15) + (-1/19:ℝ)*(x 16) + (-1/19:ℝ)*(x 17) + (-1/19:ℝ)*(x 18) + (g 7)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 7 (by decide) (by simp)
    change g 7≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row145:(-1/19:ℝ)*(x 0) + (-1/19:ℝ)*(x 1) + (-1/19:ℝ)*(x 2) + (-1/19:ℝ)*(x 3) + (-1/19:ℝ)*(x 4) + (-1/19:ℝ)*(x 5) + (-1/19:ℝ)*(x 6) + (-1/19:ℝ)*(x 7) + (-1/19:ℝ)*(x 8) + (-1/19:ℝ)*(x 9) + (-1/19:ℝ)*(x 10) + (-1/19:ℝ)*(x 11) + (-1/19:ℝ)*(x 12) + (-1/19:ℝ)*(x 13) + (-1/19:ℝ)*(x 14) + (-1/19:ℝ)*(x 15) + (-1/19:ℝ)*(x 16) + (-1/19:ℝ)*(x 17) + (-1/19:ℝ)*(x 18) + (g 8)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 8 (by decide) (by simp)
    change g 8≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row147:(-1/19:ℝ)*(x 0) + (-1/19:ℝ)*(x 1) + (-1/19:ℝ)*(x 2) + (-1/19:ℝ)*(x 3) + (-1/19:ℝ)*(x 4) + (-1/19:ℝ)*(x 5) + (-1/19:ℝ)*(x 6) + (-1/19:ℝ)*(x 7) + (-1/19:ℝ)*(x 8) + (-1/19:ℝ)*(x 9) + (-1/19:ℝ)*(x 10) + (-1/19:ℝ)*(x 11) + (-1/19:ℝ)*(x 12) + (-1/19:ℝ)*(x 13) + (-1/19:ℝ)*(x 14) + (-1/19:ℝ)*(x 15) + (-1/19:ℝ)*(x 16) + (-1/19:ℝ)*(x 17) + (-1/19:ℝ)*(x 18) + (g 9)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 9 (by decide) (by simp)
    change g 9≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row149:(-1/19:ℝ)*(x 0) + (-1/19:ℝ)*(x 1) + (-1/19:ℝ)*(x 2) + (-1/19:ℝ)*(x 3) + (-1/19:ℝ)*(x 4) + (-1/19:ℝ)*(x 5) + (-1/19:ℝ)*(x 6) + (-1/19:ℝ)*(x 7) + (-1/19:ℝ)*(x 8) + (-1/19:ℝ)*(x 9) + (-1/19:ℝ)*(x 10) + (-1/19:ℝ)*(x 11) + (-1/19:ℝ)*(x 12) + (-1/19:ℝ)*(x 13) + (-1/19:ℝ)*(x 14) + (-1/19:ℝ)*(x 15) + (-1/19:ℝ)*(x 16) + (-1/19:ℝ)*(x 17) + (-1/19:ℝ)*(x 18) + (g 10)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 10 (by decide) (by simp)
    change g 10≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row151:(-1/19:ℝ)*(x 0) + (-1/19:ℝ)*(x 1) + (-1/19:ℝ)*(x 2) + (-1/19:ℝ)*(x 3) + (-1/19:ℝ)*(x 4) + (-1/19:ℝ)*(x 5) + (-1/19:ℝ)*(x 6) + (-1/19:ℝ)*(x 7) + (-1/19:ℝ)*(x 8) + (-1/19:ℝ)*(x 9) + (-1/19:ℝ)*(x 10) + (-1/19:ℝ)*(x 11) + (-1/19:ℝ)*(x 12) + (-1/19:ℝ)*(x 13) + (-1/19:ℝ)*(x 14) + (-1/19:ℝ)*(x 15) + (-1/19:ℝ)*(x 16) + (-1/19:ℝ)*(x 17) + (-1/19:ℝ)*(x 18) + (g 11)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 11 (by decide) (by simp)
    change g 11≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row153:(-1/19:ℝ)*(x 0) + (-1/19:ℝ)*(x 1) + (-1/19:ℝ)*(x 2) + (-1/19:ℝ)*(x 3) + (-1/19:ℝ)*(x 4) + (-1/19:ℝ)*(x 5) + (-1/19:ℝ)*(x 6) + (-1/19:ℝ)*(x 7) + (-1/19:ℝ)*(x 8) + (-1/19:ℝ)*(x 9) + (-1/19:ℝ)*(x 10) + (-1/19:ℝ)*(x 11) + (-1/19:ℝ)*(x 12) + (-1/19:ℝ)*(x 13) + (-1/19:ℝ)*(x 14) + (-1/19:ℝ)*(x 15) + (-1/19:ℝ)*(x 16) + (-1/19:ℝ)*(x 17) + (-1/19:ℝ)*(x 18) + (g 12)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 12 (by decide) (by simp)
    change g 12≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row155:(-1/19:ℝ)*(x 0) + (-1/19:ℝ)*(x 1) + (-1/19:ℝ)*(x 2) + (-1/19:ℝ)*(x 3) + (-1/19:ℝ)*(x 4) + (-1/19:ℝ)*(x 5) + (-1/19:ℝ)*(x 6) + (-1/19:ℝ)*(x 7) + (-1/19:ℝ)*(x 8) + (-1/19:ℝ)*(x 9) + (-1/19:ℝ)*(x 10) + (-1/19:ℝ)*(x 11) + (-1/19:ℝ)*(x 12) + (-1/19:ℝ)*(x 13) + (-1/19:ℝ)*(x 14) + (-1/19:ℝ)*(x 15) + (-1/19:ℝ)*(x 16) + (-1/19:ℝ)*(x 17) + (-1/19:ℝ)*(x 18) + (g 13)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 13 (by decide) (by simp)
    change g 13≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row157:(-1/19:ℝ)*(x 0) + (-1/19:ℝ)*(x 1) + (-1/19:ℝ)*(x 2) + (-1/19:ℝ)*(x 3) + (-1/19:ℝ)*(x 4) + (-1/19:ℝ)*(x 5) + (-1/19:ℝ)*(x 6) + (-1/19:ℝ)*(x 7) + (-1/19:ℝ)*(x 8) + (-1/19:ℝ)*(x 9) + (-1/19:ℝ)*(x 10) + (-1/19:ℝ)*(x 11) + (-1/19:ℝ)*(x 12) + (-1/19:ℝ)*(x 13) + (-1/19:ℝ)*(x 14) + (-1/19:ℝ)*(x 15) + (-1/19:ℝ)*(x 16) + (-1/19:ℝ)*(x 17) + (-1/19:ℝ)*(x 18) + (g 14)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 14 (by decide) (by simp)
    change g 14≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row159:(-1/19:ℝ)*(x 0) + (-1/19:ℝ)*(x 1) + (-1/19:ℝ)*(x 2) + (-1/19:ℝ)*(x 3) + (-1/19:ℝ)*(x 4) + (-1/19:ℝ)*(x 5) + (-1/19:ℝ)*(x 6) + (-1/19:ℝ)*(x 7) + (-1/19:ℝ)*(x 8) + (-1/19:ℝ)*(x 9) + (-1/19:ℝ)*(x 10) + (-1/19:ℝ)*(x 11) + (-1/19:ℝ)*(x 12) + (-1/19:ℝ)*(x 13) + (-1/19:ℝ)*(x 14) + (-1/19:ℝ)*(x 15) + (-1/19:ℝ)*(x 16) + (-1/19:ℝ)*(x 17) + (-1/19:ℝ)*(x 18) + (g 15)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 15 (by decide) (by simp)
    change g 15≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row161:(-1/19:ℝ)*(x 0) + (-1/19:ℝ)*(x 1) + (-1/19:ℝ)*(x 2) + (-1/19:ℝ)*(x 3) + (-1/19:ℝ)*(x 4) + (-1/19:ℝ)*(x 5) + (-1/19:ℝ)*(x 6) + (-1/19:ℝ)*(x 7) + (-1/19:ℝ)*(x 8) + (-1/19:ℝ)*(x 9) + (-1/19:ℝ)*(x 10) + (-1/19:ℝ)*(x 11) + (-1/19:ℝ)*(x 12) + (-1/19:ℝ)*(x 13) + (-1/19:ℝ)*(x 14) + (-1/19:ℝ)*(x 15) + (-1/19:ℝ)*(x 16) + (-1/19:ℝ)*(x 17) + (-1/19:ℝ)*(x 18) + (g 16)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 16 (by decide) (by simp)
    change g 16≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row163:(-1/19:ℝ)*(x 0) + (-1/19:ℝ)*(x 1) + (-1/19:ℝ)*(x 2) + (-1/19:ℝ)*(x 3) + (-1/19:ℝ)*(x 4) + (-1/19:ℝ)*(x 5) + (-1/19:ℝ)*(x 6) + (-1/19:ℝ)*(x 7) + (-1/19:ℝ)*(x 8) + (-1/19:ℝ)*(x 9) + (-1/19:ℝ)*(x 10) + (-1/19:ℝ)*(x 11) + (-1/19:ℝ)*(x 12) + (-1/19:ℝ)*(x 13) + (-1/19:ℝ)*(x 14) + (-1/19:ℝ)*(x 15) + (-1/19:ℝ)*(x 16) + (-1/19:ℝ)*(x 17) + (-1/19:ℝ)*(x 18) + (g 17)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 17 (by decide) (by simp)
    change g 17≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row165:(-1/19:ℝ)*(x 0) + (-1/19:ℝ)*(x 1) + (-1/19:ℝ)*(x 2) + (-1/19:ℝ)*(x 3) + (-1/19:ℝ)*(x 4) + (-1/19:ℝ)*(x 5) + (-1/19:ℝ)*(x 6) + (-1/19:ℝ)*(x 7) + (-1/19:ℝ)*(x 8) + (-1/19:ℝ)*(x 9) + (-1/19:ℝ)*(x 10) + (-1/19:ℝ)*(x 11) + (-1/19:ℝ)*(x 12) + (-1/19:ℝ)*(x 13) + (-1/19:ℝ)*(x 14) + (-1/19:ℝ)*(x 15) + (-1/19:ℝ)*(x 16) + (-1/19:ℝ)*(x 17) + (-1/19:ℝ)*(x 18) + (g 18)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 18 (by decide) (by simp)
    change g 18≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row167:(-1/19:ℝ)*(x 0) + (-1/19:ℝ)*(x 1) + (-1/19:ℝ)*(x 2) + (-1/19:ℝ)*(x 3) + (-1/19:ℝ)*(x 4) + (-1/19:ℝ)*(x 5) + (-1/19:ℝ)*(x 6) + (-1/19:ℝ)*(x 7) + (-1/19:ℝ)*(x 8) + (-1/19:ℝ)*(x 9) + (-1/19:ℝ)*(x 10) + (-1/19:ℝ)*(x 11) + (-1/19:ℝ)*(x 12) + (-1/19:ℝ)*(x 13) + (-1/19:ℝ)*(x 14) + (-1/19:ℝ)*(x 15) + (-1/19:ℝ)*(x 16) + (-1/19:ℝ)*(x 17) + (-1/19:ℝ)*(x 18) + (g 19)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 19 (by decide) (by simp)
    change g 19≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have cert:=avg_active_19_dual B (F B) (F 0) x y g row0 row6 row10 row12 row14 row17 row20 row24 row26 row28 row34 row38 row41 row45 row49 row52 row56 row59 row64 row66 row71 row73 row78 row80 row85 row87 row92 row94 row99 row101 row106 row108 row113 row115 row120 row122 row127 row128 row129 row132 row134 row136 row138 row139 row140 row141 row143 row145 row147 row149 row151 row153 row155 row157 row159 row161 row163 row165 row167
  have E:=averaged_E_sum M muB 19 (by simp)
  have D:=averaged_D_sum M hF muB bounds 19 (by simp)
  have eFull:subsetAvg (univ:Finset (Fin 19)) 19 (subsetE M)=subsetE M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 19)) (subsetE M)
  have dFull:subsetAvg (univ:Finset (Fin 19)) 19 (subsetD M)=subsetD M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 19)) (subsetD M)
  rw [eFull] at E
  rw [dFull] at D
  change subsetE M univ=∑ j∈range 19,v (j+1) at E
  change subsetD M univ=∑ j∈range 19,g (j+1) at D
  simp only [sum_range_succ,sum_range_zero,zero_add] at E D
  rw [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19] at E
  unfold subsetE base at E
  unfold subsetD at D
  norm_num at E D
  linarith only [E,D,cert]

#print axioms avg_active_19_dual
#print axioms average_exact_active_19_sorted
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

theorem active_19_exact_bound (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)(card:S.card=19)
    (active:∀ i∈S,B≤F (c i)):
    1197*M.RB S≤1214*M.HB S:=by
  obtain ⟨v,hv,sort⟩:=descending_enumeration c 19 S card
  have vu:(univ:Finset (Fin 19)).map v⊆U:=by rw [hv]; exact hs
  let Q:=restrictRecurrences M v vu
  have vb:∀ i∈(univ:Finset (Fin 19)),((c∘v) i:ℝ)≤B:=by
    intro i hi
    apply bounds (v i);apply hs
    rw [←hv];exact mem_map.mpr ⟨i,hi,rfl⟩
  have va:∀ i:Fin 19, B≤F ((c∘v) i):=by
    intro i;apply active (v i);rw [←hv];exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have H:=average_exact_active_19_sorted Q hF muB vb va sort
  change 1197*M.RB (univ.map v)≤1214*M.HB (univ.map v) at H
  rwa [hv] at H

theorem active_19_pruned_bound (M:Recurrences F c B U)(hF:StageShape F)
    (B0:0≤B)(bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)
    (card:(activeSet F B c S).card=19):
    1197*M.RB S≤1214*M.HB S:=by
  rcases le_or_gt B (F 0) with h|h
  · have E:=high_mean_full_eq M hF h bounds S hs
    have H:=B0.trans (hb_ge M hF S hs)
    linarith only [E,H]
  · have R:=rb_eq_prune M hF S hs
    have H:=hb_ge_prune M hF bounds S hs
    have A:=active_19_exact_bound M hF h.le bounds (activeSet F B c S) ((active_subset S).trans hs) card
      (fun i hi=>(active_mem S i).mp hi |>.2)
    linarith only [R,H,A]

theorem actual_integrable_19_active {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x→(c i:ℝ)≤(c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let G:=oneRandomStages F c x
    (activeSet F B c U).card=19 → 1197*revealedOrder G≤1214*hiddenOrder G:=by
  dsimp only
  intro card
  let F:=integralStage P X
  let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
  let G:=oneRandomStages F c x
  have shape:=integrable_stage_shape P X hx ix px
  have xu:x∉U:=by simp [U]
  have bu:b∉U:=by simp [U]
  have ub:∀ i∈U,(c i:ℝ)≤(c b:ℝ):=by
    intro i hi
    exact bounds i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
  let Q:=actualRecurrences F shape c x b bx U xu bu ub
  have H:=active_19_pruned_bound Q shape (NNReal.coe_nonneg _) ub U Subset.rfl card
  change 1197*revTest G id (insert b (insert x U))≤1214*hidSet G (insert b (insert x U)) at H
  have E:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by
    ext i; simp [U];tauto
  rw [E] at H
  change 1197*revealedOrder G≤1214*hiddenOrder G
  simpa [revTest,hidSet,revealedOrder,hiddenOrder] using H

#print axioms active_19_exact_bound
#print axioms active_19_pruned_bound
#print axioms actual_integrable_19_active


end
end HeterogeneousSure
end OrderValue
