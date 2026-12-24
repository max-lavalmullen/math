import MathProofs.OrderValueActiveCounts.AverageDual18
import MathProofs.OrderValueActiveCounts.AverageWeights18
import MathProofs.OrderValueActiveCounts.AverageActiveRecurrences
import MathProofs.OrderValueActiveCounts.SortedRecurrences
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0

/-- Same sharp bound from subset-cardinality averages. -/
theorem average_exact_active_18_sorted {F:ℝ→ℝ}{c:Fin 18→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 18)),(c i:ℝ)≤B)
    (act:∀ i:Fin 18, B≤F (c i))(sorted:Antitone c):
    5411*M.RB univ≤5491*M.HB univ:=by
  let x:Fin 18→ℝ:=fun i=>deficit F B (c i)
  let y:Fin 18→ℝ:=fun i=>surplus F B (c i)
  let g:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetG M)
  let v:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetV M)
  have v0:v 0=0:=by
    simp [v,subsetAvg_zero,subsetV_empty M muB]
  have enum:(univ:Finset (Fin 18))=({0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17}:Finset (Fin 18)):=by decide
  have w1:subsetAvg (univ:Finset (Fin 18)) 1 (fun T=>F (top c T)-B)=(1/18:ℝ)*(y 0) + (1/18:ℝ)*(y 1) + (1/18:ℝ)*(y 2) + (1/18:ℝ)*(y 3) + (1/18:ℝ)*(y 4) + (1/18:ℝ)*(y 5) + (1/18:ℝ)*(y 6) + (1/18:ℝ)*(y 7) + (1/18:ℝ)*(y 8) + (1/18:ℝ)*(y 9) + (1/18:ℝ)*(y 10) + (1/18:ℝ)*(y 11) + (1/18:ℝ)*(y 12) + (1/18:ℝ)*(y 13) + (1/18:ℝ)*(y 14) + (1/18:ℝ)*(y 15) + (1/18:ℝ)*(y 16) + (1/18:ℝ)*(y 17):=by
    rw [averaged_rank_max c sorted F B 0]
    change (∑ i:Fin 18, ((18-1-i.val).choose 0:ℝ)*y i)/(Nat.choose 18 1:ℝ)=_
    exact rank_weights_18_1 y
  have v1:v 1=(1/18:ℝ)*(y 0) + (1/18:ℝ)*(y 1) + (1/18:ℝ)*(y 2) + (1/18:ℝ)*(y 3) + (1/18:ℝ)*(y 4) + (1/18:ℝ)*(y 5) + (1/18:ℝ)*(y 6) + (1/18:ℝ)*(y 7) + (1/18:ℝ)*(y 8) + (1/18:ℝ)*(y 9) + (1/18:ℝ)*(y 10) + (1/18:ℝ)*(y 11) + (1/18:ℝ)*(y 12) + (1/18:ℝ)*(y 13) + (1/18:ℝ)*(y 14) + (1/18:ℝ)*(y 15) + (1/18:ℝ)*(y 16) + (1/18:ℝ)*(y 17):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 0 (by simp)
    change v 1=subsetAvg univ 1 (fun T=>F (top c T)-B)+v 0 at H
    linarith only [H,w1,v0]
  have w2:subsetAvg (univ:Finset (Fin 18)) 2 (fun T=>F (top c T)-B)=(1/9:ℝ)*(y 0) + (16/153:ℝ)*(y 1) + (5/51:ℝ)*(y 2) + (14/153:ℝ)*(y 3) + (13/153:ℝ)*(y 4) + (4/51:ℝ)*(y 5) + (11/153:ℝ)*(y 6) + (10/153:ℝ)*(y 7) + (1/17:ℝ)*(y 8) + (8/153:ℝ)*(y 9) + (7/153:ℝ)*(y 10) + (2/51:ℝ)*(y 11) + (5/153:ℝ)*(y 12) + (4/153:ℝ)*(y 13) + (1/51:ℝ)*(y 14) + (2/153:ℝ)*(y 15) + (1/153:ℝ)*(y 16):=by
    rw [averaged_rank_max c sorted F B 1]
    change (∑ i:Fin 18, ((18-1-i.val).choose 1:ℝ)*y i)/(Nat.choose 18 2:ℝ)=_
    exact rank_weights_18_2 y
  have v2:v 2=(1/6:ℝ)*(y 0) + (49/306:ℝ)*(y 1) + (47/306:ℝ)*(y 2) + (5/34:ℝ)*(y 3) + (43/306:ℝ)*(y 4) + (41/306:ℝ)*(y 5) + (13/102:ℝ)*(y 6) + (37/306:ℝ)*(y 7) + (35/306:ℝ)*(y 8) + (11/102:ℝ)*(y 9) + (31/306:ℝ)*(y 10) + (29/306:ℝ)*(y 11) + (3/34:ℝ)*(y 12) + (25/306:ℝ)*(y 13) + (23/306:ℝ)*(y 14) + (7/102:ℝ)*(y 15) + (19/306:ℝ)*(y 16) + (1/18:ℝ)*(y 17):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 1 (by simp)
    change v 2=subsetAvg univ 2 (fun T=>F (top c T)-B)+v 1 at H
    linarith only [H,w2,v1]
  have w3:subsetAvg (univ:Finset (Fin 18)) 3 (fun T=>F (top c T)-B)=(1/6:ℝ)*(y 0) + (5/34:ℝ)*(y 1) + (35/272:ℝ)*(y 2) + (91/816:ℝ)*(y 3) + (13/136:ℝ)*(y 4) + (11/136:ℝ)*(y 5) + (55/816:ℝ)*(y 6) + (15/272:ℝ)*(y 7) + (3/68:ℝ)*(y 8) + (7/204:ℝ)*(y 9) + (7/272:ℝ)*(y 10) + (5/272:ℝ)*(y 11) + (5/408:ℝ)*(y 12) + (1/136:ℝ)*(y 13) + (1/272:ℝ)*(y 14) + (1/816:ℝ)*(y 15):=by
    rw [averaged_rank_max c sorted F B 2]
    change (∑ i:Fin 18, ((18-1-i.val).choose 2:ℝ)*y i)/(Nat.choose 18 3:ℝ)=_
    exact rank_weights_18_3 y
  have v3:v 3=(1/3:ℝ)*(y 0) + (47/153:ℝ)*(y 1) + (691/2448:ℝ)*(y 2) + (211/816:ℝ)*(y 3) + (17/72:ℝ)*(y 4) + (263/1224:ℝ)*(y 5) + (53/272:ℝ)*(y 6) + (431/2448:ℝ)*(y 7) + (97/612:ℝ)*(y 8) + (29/204:ℝ)*(y 9) + (311/2448:ℝ)*(y 10) + (277/2448:ℝ)*(y 11) + (41/408:ℝ)*(y 12) + (109/1224:ℝ)*(y 13) + (193/2448:ℝ)*(y 14) + (19/272:ℝ)*(y 15) + (19/306:ℝ)*(y 16) + (1/18:ℝ)*(y 17):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 2 (by simp)
    change v 3=subsetAvg univ 3 (fun T=>F (top c T)-B)+v 2 at H
    linarith only [H,w3,v2]
  have w4:subsetAvg (univ:Finset (Fin 18)) 4 (fun T=>F (top c T)-B)=(2/9:ℝ)*(y 0) + (28/153:ℝ)*(y 1) + (91/612:ℝ)*(y 2) + (91/765:ℝ)*(y 3) + (143/1530:ℝ)*(y 4) + (11/153:ℝ)*(y 5) + (11/204:ℝ)*(y 6) + (2/51:ℝ)*(y 7) + (7/255:ℝ)*(y 8) + (14/765:ℝ)*(y 9) + (7/612:ℝ)*(y 10) + (1/153:ℝ)*(y 11) + (1/306:ℝ)*(y 12) + (1/765:ℝ)*(y 13) + (1/3060:ℝ)*(y 14):=by
    rw [averaged_rank_max c sorted F B 3]
    change (∑ i:Fin 18, ((18-1-i.val).choose 3:ℝ)*y i)/(Nat.choose 18 4:ℝ)=_
    exact rank_weights_18_4 y
  have v4:v 4=(5/9:ℝ)*(y 0) + (25/51:ℝ)*(y 1) + (1055/2448:ℝ)*(y 2) + (4621/12240:ℝ)*(y 3) + (2017/6120:ℝ)*(y 4) + (39/136:ℝ)*(y 5) + (203/816:ℝ)*(y 6) + (31/144:ℝ)*(y 7) + (569/3060:ℝ)*(y 8) + (491/3060:ℝ)*(y 9) + (113/816:ℝ)*(y 10) + (293/2448:ℝ)*(y 11) + (127/1224:ℝ)*(y 12) + (553/6120:ℝ)*(y 13) + (19/240:ℝ)*(y 14) + (19/272:ℝ)*(y 15) + (19/306:ℝ)*(y 16) + (1/18:ℝ)*(y 17):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 3 (by simp)
    change v 4=subsetAvg univ 4 (fun T=>F (top c T)-B)+v 3 at H
    linarith only [H,w4,v3]
  have w5:subsetAvg (univ:Finset (Fin 18)) 5 (fun T=>F (top c T)-B)=(5/18:ℝ)*(y 0) + (65/306:ℝ)*(y 1) + (65/408:ℝ)*(y 2) + (143/1224:ℝ)*(y 3) + (715/8568:ℝ)*(y 4) + (55/952:ℝ)*(y 5) + (55/1428:ℝ)*(y 6) + (5/204:ℝ)*(y 7) + (1/68:ℝ)*(y 8) + (5/612:ℝ)*(y 9) + (5/1224:ℝ)*(y 10) + (5/2856:ℝ)*(y 11) + (5/8568:ℝ)*(y 12) + (1/8568:ℝ)*(y 13):=by
    rw [averaged_rank_max c sorted F B 4]
    change (∑ i:Fin 18, ((18-1-i.val).choose 4:ℝ)*y i)/(Nat.choose 18 5:ℝ)=_
    exact rank_weights_18_5 y
  have v5:v 5=(5/6:ℝ)*(y 0) + (215/306:ℝ)*(y 1) + (85/144:ℝ)*(y 2) + (2017/4080:ℝ)*(y 3) + (983/2380:ℝ)*(y 4) + (41/119:ℝ)*(y 5) + (547/1904:ℝ)*(y 6) + (587/2448:ℝ)*(y 7) + (307/1530:ℝ)*(y 8) + (43/255:ℝ)*(y 9) + (349/2448:ℝ)*(y 10) + (2081/17136:ℝ)*(y 11) + (149/1428:ℝ)*(y 12) + (19/210:ℝ)*(y 13) + (19/240:ℝ)*(y 14) + (19/272:ℝ)*(y 15) + (19/306:ℝ)*(y 16) + (1/18:ℝ)*(y 17):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 4 (by simp)
    change v 5=subsetAvg univ 5 (fun T=>F (top c T)-B)+v 4 at H
    linarith only [H,w5,v4]
  have w6:subsetAvg (univ:Finset (Fin 18)) 6 (fun T=>F (top c T)-B)=(1/3:ℝ)*(y 0) + (4/17:ℝ)*(y 1) + (11/68:ℝ)*(y 2) + (11/102:ℝ)*(y 3) + (33/476:ℝ)*(y 4) + (66/1547:ℝ)*(y 5) + (11/442:ℝ)*(y 6) + (3/221:ℝ)*(y 7) + (3/442:ℝ)*(y 8) + (2/663:ℝ)*(y 9) + (1/884:ℝ)*(y 10) + (1/3094:ℝ)*(y 11) + (1/18564:ℝ)*(y 12):=by
    rw [averaged_rank_max c sorted F B 5]
    change (∑ i:Fin 18, ((18-1-i.val).choose 5:ℝ)*y i)/(Nat.choose 18 6:ℝ)=_
    exact rank_weights_18_6 y
  have v6:v 6=(7/6:ℝ)*(y 0) + (287/306:ℝ)*(y 1) + (1841/2448:ℝ)*(y 2) + (819/1360:ℝ)*(y 3) + (41/85:ℝ)*(y 4) + (599/1547:ℝ)*(y 5) + (7727/24752:ℝ)*(y 6) + (8063/31824:ℝ)*(y 7) + (2063/9945:ℝ)*(y 8) + (569/3315:ℝ)*(y 9) + (269/1872:ℝ)*(y 10) + (3875/31824:ℝ)*(y 11) + (19/182:ℝ)*(y 12) + (19/210:ℝ)*(y 13) + (19/240:ℝ)*(y 14) + (19/272:ℝ)*(y 15) + (19/306:ℝ)*(y 16) + (1/18:ℝ)*(y 17):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 5 (by simp)
    change v 6=subsetAvg univ 6 (fun T=>F (top c T)-B)+v 5 at H
    linarith only [H,w6,v5]
  have w7:subsetAvg (univ:Finset (Fin 18)) 7 (fun T=>F (top c T)-B)=(7/18:ℝ)*(y 0) + (77/306:ℝ)*(y 1) + (385/2448:ℝ)*(y 2) + (77/816:ℝ)*(y 3) + (11/204:ℝ)*(y 4) + (77/2652:ℝ)*(y 5) + (77/5304:ℝ)*(y 6) + (35/5304:ℝ)*(y 7) + (7/2652:ℝ)*(y 8) + (7/7956:ℝ)*(y 9) + (7/31824:ℝ)*(y 10) + (1/31824:ℝ)*(y 11):=by
    rw [averaged_rank_max c sorted F B 6]
    change (∑ i:Fin 18, ((18-1-i.val).choose 6:ℝ)*y i)/(Nat.choose 18 7:ℝ)=_
    exact rank_weights_18_7 y
  have v7:v 7=(14/9:ℝ)*(y 0) + (182/153:ℝ)*(y 1) + (371/408:ℝ)*(y 2) + (1421/2040:ℝ)*(y 3) + (547/1020:ℝ)*(y 4) + (7727/18564:ℝ)*(y 5) + (1427/4368:ℝ)*(y 6) + (8273/31824:ℝ)*(y 7) + (8357/39780:ℝ)*(y 8) + (6863/39780:ℝ)*(y 9) + (1145/7956:ℝ)*(y 10) + (19/156:ℝ)*(y 11) + (19/182:ℝ)*(y 12) + (19/210:ℝ)*(y 13) + (19/240:ℝ)*(y 14) + (19/272:ℝ)*(y 15) + (19/306:ℝ)*(y 16) + (1/18:ℝ)*(y 17):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 6 (by simp)
    change v 7=subsetAvg univ 7 (fun T=>F (top c T)-B)+v 6 at H
    linarith only [H,w7,v6]
  have w8:subsetAvg (univ:Finset (Fin 18)) 8 (fun T=>F (top c T)-B)=(4/9:ℝ)*(y 0) + (40/153:ℝ)*(y 1) + (5/34:ℝ)*(y 2) + (4/51:ℝ)*(y 3) + (2/51:ℝ)*(y 4) + (4/221:ℝ)*(y 5) + (5/663:ℝ)*(y 6) + (20/7293:ℝ)*(y 7) + (2/2431:ℝ)*(y 8) + (4/21879:ℝ)*(y 9) + (1/43758:ℝ)*(y 10):=by
    rw [averaged_rank_max c sorted F B 7]
    change (∑ i:Fin 18, ((18-1-i.val).choose 7:ℝ)*y i)/(Nat.choose 18 8:ℝ)=_
    exact rank_weights_18_8 y
  have v8:v 8=2*(y 0) + (74/51:ℝ)*(y 1) + (431/408:ℝ)*(y 2) + (31/40:ℝ)*(y 3) + (587/1020:ℝ)*(y 4) + (8063/18564:ℝ)*(y 5) + (8273/24752:ℝ)*(y 6) + (91963/350064:ℝ)*(y 7) + (7099/33660:ℝ)*(y 8) + (8397/48620:ℝ)*(y 9) + (19/132:ℝ)*(y 10) + (19/156:ℝ)*(y 11) + (19/182:ℝ)*(y 12) + (19/210:ℝ)*(y 13) + (19/240:ℝ)*(y 14) + (19/272:ℝ)*(y 15) + (19/306:ℝ)*(y 16) + (1/18:ℝ)*(y 17):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 7 (by simp)
    change v 8=subsetAvg univ 8 (fun T=>F (top c T)-B)+v 7 at H
    linarith only [H,w8,v7]
  have w9:subsetAvg (univ:Finset (Fin 18)) 9 (fun T=>F (top c T)-B)=(1/2:ℝ)*(y 0) + (9/34:ℝ)*(y 1) + (9/68:ℝ)*(y 2) + (21/340:ℝ)*(y 3) + (9/340:ℝ)*(y 4) + (9/884:ℝ)*(y 5) + (3/884:ℝ)*(y 6) + (9/9724:ℝ)*(y 7) + (9/48620:ℝ)*(y 8) + (1/48620:ℝ)*(y 9):=by
    rw [averaged_rank_max c sorted F B 8]
    change (∑ i:Fin 18, ((18-1-i.val).choose 8:ℝ)*y i)/(Nat.choose 18 9:ℝ)=_
    exact rank_weights_18_9 y
  have v9:v 9=(5/2:ℝ)*(y 0) + (175/102:ℝ)*(y 1) + (485/408:ℝ)*(y 2) + (569/680:ℝ)*(y 3) + (307/510:ℝ)*(y 4) + (2063/4641:ℝ)*(y 5) + (8357/24752:ℝ)*(y 6) + (7099/26928:ℝ)*(y 7) + (23092/109395:ℝ)*(y 8) + (19/110:ℝ)*(y 9) + (19/132:ℝ)*(y 10) + (19/156:ℝ)*(y 11) + (19/182:ℝ)*(y 12) + (19/210:ℝ)*(y 13) + (19/240:ℝ)*(y 14) + (19/272:ℝ)*(y 15) + (19/306:ℝ)*(y 16) + (1/18:ℝ)*(y 17):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 8 (by simp)
    change v 9=subsetAvg univ 9 (fun T=>F (top c T)-B)+v 8 at H
    linarith only [H,w9,v8]
  have w10:subsetAvg (univ:Finset (Fin 18)) 10 (fun T=>F (top c T)-B)=(5/9:ℝ)*(y 0) + (40/153:ℝ)*(y 1) + (35/306:ℝ)*(y 2) + (7/153:ℝ)*(y 3) + (5/306:ℝ)*(y 4) + (10/1989:ℝ)*(y 5) + (5/3978:ℝ)*(y 6) + (5/21879:ℝ)*(y 7) + (1/43758:ℝ)*(y 8):=by
    rw [averaged_rank_max c sorted F B 9]
    change (∑ i:Fin 18, ((18-1-i.val).choose 9:ℝ)*y i)/(Nat.choose 18 10:ℝ)=_
    exact rank_weights_18_10 y
  have v10:v 10=(55/18:ℝ)*(y 0) + (605/306:ℝ)*(y 1) + (1595/1224:ℝ)*(y 2) + (5401/6120:ℝ)*(y 3) + (473/765:ℝ)*(y 4) + (6259/13923:ℝ)*(y 5) + (75493/222768:ℝ)*(y 6) + (933/3536:ℝ)*(y 7) + (19/90:ℝ)*(y 8) + (19/110:ℝ)*(y 9) + (19/132:ℝ)*(y 10) + (19/156:ℝ)*(y 11) + (19/182:ℝ)*(y 12) + (19/210:ℝ)*(y 13) + (19/240:ℝ)*(y 14) + (19/272:ℝ)*(y 15) + (19/306:ℝ)*(y 16) + (1/18:ℝ)*(y 17):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 9 (by simp)
    change v 10=subsetAvg univ 10 (fun T=>F (top c T)-B)+v 9 at H
    linarith only [H,w10,v9]
  have w11:subsetAvg (univ:Finset (Fin 18)) 11 (fun T=>F (top c T)-B)=(11/18:ℝ)*(y 0) + (77/306:ℝ)*(y 1) + (77/816:ℝ)*(y 2) + (77/2448:ℝ)*(y 3) + (11/1224:ℝ)*(y 4) + (11/5304:ℝ)*(y 5) + (11/31824:ℝ)*(y 6) + (1/31824:ℝ)*(y 7):=by
    rw [averaged_rank_max c sorted F B 10]
    change (∑ i:Fin 18, ((18-1-i.val).choose 10:ℝ)*y i)/(Nat.choose 18 11:ℝ)=_
    exact rank_weights_18_11 y
  have v11:v 11=(11/3:ℝ)*(y 0) + (341/153:ℝ)*(y 1) + (3421/2448:ℝ)*(y 2) + (1243/1360:ℝ)*(y 3) + (3839/6120:ℝ)*(y 4) + (2959/6552:ℝ)*(y 5) + (12595/37128:ℝ)*(y 6) + (19/72:ℝ)*(y 7) + (19/90:ℝ)*(y 8) + (19/110:ℝ)*(y 9) + (19/132:ℝ)*(y 10) + (19/156:ℝ)*(y 11) + (19/182:ℝ)*(y 12) + (19/210:ℝ)*(y 13) + (19/240:ℝ)*(y 14) + (19/272:ℝ)*(y 15) + (19/306:ℝ)*(y 16) + (1/18:ℝ)*(y 17):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 10 (by simp)
    change v 11=subsetAvg univ 11 (fun T=>F (top c T)-B)+v 10 at H
    linarith only [H,w11,v10]
  have w12:subsetAvg (univ:Finset (Fin 18)) 12 (fun T=>F (top c T)-B)=(2/3:ℝ)*(y 0) + (4/17:ℝ)*(y 1) + (5/68:ℝ)*(y 2) + (1/51:ℝ)*(y 3) + (1/238:ℝ)*(y 4) + (1/1547:ℝ)*(y 5) + (1/18564:ℝ)*(y 6):=by
    rw [averaged_rank_max c sorted F B 11]
    change (∑ i:Fin 18, ((18-1-i.val).choose 11:ℝ)*y i)/(Nat.choose 18 12:ℝ)=_
    exact rank_weights_18_12 y
  have v12:v 12=(13/3:ℝ)*(y 0) + (377/153:ℝ)*(y 1) + (3601/2448:ℝ)*(y 2) + (3809/4080:ℝ)*(y 3) + (27053/42840:ℝ)*(y 4) + (3875/8568:ℝ)*(y 5) + (19/56:ℝ)*(y 6) + (19/72:ℝ)*(y 7) + (19/90:ℝ)*(y 8) + (19/110:ℝ)*(y 9) + (19/132:ℝ)*(y 10) + (19/156:ℝ)*(y 11) + (19/182:ℝ)*(y 12) + (19/210:ℝ)*(y 13) + (19/240:ℝ)*(y 14) + (19/272:ℝ)*(y 15) + (19/306:ℝ)*(y 16) + (1/18:ℝ)*(y 17):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 11 (by simp)
    change v 12=subsetAvg univ 12 (fun T=>F (top c T)-B)+v 11 at H
    linarith only [H,w12,v11]
  have w13:subsetAvg (univ:Finset (Fin 18)) 13 (fun T=>F (top c T)-B)=(13/18:ℝ)*(y 0) + (65/306:ℝ)*(y 1) + (65/1224:ℝ)*(y 2) + (13/1224:ℝ)*(y 3) + (13/8568:ℝ)*(y 4) + (1/8568:ℝ)*(y 5):=by
    rw [averaged_rank_max c sorted F B 12]
    change (∑ i:Fin 18, ((18-1-i.val).choose 12:ℝ)*y i)/(Nat.choose 18 13:ℝ)=_
    exact rank_weights_18_13 y
  have v13:v 13=(91/18:ℝ)*(y 0) + (91/34:ℝ)*(y 1) + (3731/2448:ℝ)*(y 2) + (11557/12240:ℝ)*(y 3) + (1937/3060:ℝ)*(y 4) + (19/42:ℝ)*(y 5) + (19/56:ℝ)*(y 6) + (19/72:ℝ)*(y 7) + (19/90:ℝ)*(y 8) + (19/110:ℝ)*(y 9) + (19/132:ℝ)*(y 10) + (19/156:ℝ)*(y 11) + (19/182:ℝ)*(y 12) + (19/210:ℝ)*(y 13) + (19/240:ℝ)*(y 14) + (19/272:ℝ)*(y 15) + (19/306:ℝ)*(y 16) + (1/18:ℝ)*(y 17):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 12 (by simp)
    change v 13=subsetAvg univ 13 (fun T=>F (top c T)-B)+v 12 at H
    linarith only [H,w13,v12]
  have w14:subsetAvg (univ:Finset (Fin 18)) 14 (fun T=>F (top c T)-B)=(7/9:ℝ)*(y 0) + (28/153:ℝ)*(y 1) + (7/204:ℝ)*(y 2) + (7/1530:ℝ)*(y 3) + (1/3060:ℝ)*(y 4):=by
    rw [averaged_rank_max c sorted F B 13]
    change (∑ i:Fin 18, ((18-1-i.val).choose 13:ℝ)*y i)/(Nat.choose 18 14:ℝ)=_
    exact rank_weights_18_14 y
  have v14:v 14=(35/6:ℝ)*(y 0) + (875/306:ℝ)*(y 1) + (3815/2448:ℝ)*(y 2) + (3871/4080:ℝ)*(y 3) + (19/30:ℝ)*(y 4) + (19/42:ℝ)*(y 5) + (19/56:ℝ)*(y 6) + (19/72:ℝ)*(y 7) + (19/90:ℝ)*(y 8) + (19/110:ℝ)*(y 9) + (19/132:ℝ)*(y 10) + (19/156:ℝ)*(y 11) + (19/182:ℝ)*(y 12) + (19/210:ℝ)*(y 13) + (19/240:ℝ)*(y 14) + (19/272:ℝ)*(y 15) + (19/306:ℝ)*(y 16) + (1/18:ℝ)*(y 17):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 13 (by simp)
    change v 14=subsetAvg univ 14 (fun T=>F (top c T)-B)+v 13 at H
    linarith only [H,w14,v13]
  have w15:subsetAvg (univ:Finset (Fin 18)) 15 (fun T=>F (top c T)-B)=(5/6:ℝ)*(y 0) + (5/34:ℝ)*(y 1) + (5/272:ℝ)*(y 2) + (1/816:ℝ)*(y 3):=by
    rw [averaged_rank_max c sorted F B 14]
    change (∑ i:Fin 18, ((18-1-i.val).choose 14:ℝ)*y i)/(Nat.choose 18 15:ℝ)=_
    exact rank_weights_18_15 y
  have v15:v 15=(20/3:ℝ)*(y 0) + (460/153:ℝ)*(y 1) + (965/612:ℝ)*(y 2) + (19/20:ℝ)*(y 3) + (19/30:ℝ)*(y 4) + (19/42:ℝ)*(y 5) + (19/56:ℝ)*(y 6) + (19/72:ℝ)*(y 7) + (19/90:ℝ)*(y 8) + (19/110:ℝ)*(y 9) + (19/132:ℝ)*(y 10) + (19/156:ℝ)*(y 11) + (19/182:ℝ)*(y 12) + (19/210:ℝ)*(y 13) + (19/240:ℝ)*(y 14) + (19/272:ℝ)*(y 15) + (19/306:ℝ)*(y 16) + (1/18:ℝ)*(y 17):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 14 (by simp)
    change v 15=subsetAvg univ 15 (fun T=>F (top c T)-B)+v 14 at H
    linarith only [H,w15,v14]
  have w16:subsetAvg (univ:Finset (Fin 18)) 16 (fun T=>F (top c T)-B)=(8/9:ℝ)*(y 0) + (16/153:ℝ)*(y 1) + (1/153:ℝ)*(y 2):=by
    rw [averaged_rank_max c sorted F B 15]
    change (∑ i:Fin 18, ((18-1-i.val).choose 15:ℝ)*y i)/(Nat.choose 18 16:ℝ)=_
    exact rank_weights_18_16 y
  have v16:v 16=(68/9:ℝ)*(y 0) + (28/9:ℝ)*(y 1) + (19/12:ℝ)*(y 2) + (19/20:ℝ)*(y 3) + (19/30:ℝ)*(y 4) + (19/42:ℝ)*(y 5) + (19/56:ℝ)*(y 6) + (19/72:ℝ)*(y 7) + (19/90:ℝ)*(y 8) + (19/110:ℝ)*(y 9) + (19/132:ℝ)*(y 10) + (19/156:ℝ)*(y 11) + (19/182:ℝ)*(y 12) + (19/210:ℝ)*(y 13) + (19/240:ℝ)*(y 14) + (19/272:ℝ)*(y 15) + (19/306:ℝ)*(y 16) + (1/18:ℝ)*(y 17):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 15 (by simp)
    change v 16=subsetAvg univ 16 (fun T=>F (top c T)-B)+v 15 at H
    linarith only [H,w16,v15]
  have w17:subsetAvg (univ:Finset (Fin 18)) 17 (fun T=>F (top c T)-B)=(17/18:ℝ)*(y 0) + (1/18:ℝ)*(y 1):=by
    rw [averaged_rank_max c sorted F B 16]
    change (∑ i:Fin 18, ((18-1-i.val).choose 16:ℝ)*y i)/(Nat.choose 18 17:ℝ)=_
    exact rank_weights_18_17 y
  have v17:v 17=(17/2:ℝ)*(y 0) + (19/6:ℝ)*(y 1) + (19/12:ℝ)*(y 2) + (19/20:ℝ)*(y 3) + (19/30:ℝ)*(y 4) + (19/42:ℝ)*(y 5) + (19/56:ℝ)*(y 6) + (19/72:ℝ)*(y 7) + (19/90:ℝ)*(y 8) + (19/110:ℝ)*(y 9) + (19/132:ℝ)*(y 10) + (19/156:ℝ)*(y 11) + (19/182:ℝ)*(y 12) + (19/210:ℝ)*(y 13) + (19/240:ℝ)*(y 14) + (19/272:ℝ)*(y 15) + (19/306:ℝ)*(y 16) + (1/18:ℝ)*(y 17):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 16 (by simp)
    change v 17=subsetAvg univ 17 (fun T=>F (top c T)-B)+v 16 at H
    linarith only [H,w17,v16]
  have w18:subsetAvg (univ:Finset (Fin 18)) 18 (fun T=>F (top c T)-B)=(y 0):=by
    rw [averaged_rank_max c sorted F B 17]
    change (∑ i:Fin 18, ((18-1-i.val).choose 17:ℝ)*y i)/(Nat.choose 18 18:ℝ)=_
    exact rank_weights_18_18 y
  have v18:v 18=(19/2:ℝ)*(y 0) + (19/6:ℝ)*(y 1) + (19/12:ℝ)*(y 2) + (19/20:ℝ)*(y 3) + (19/30:ℝ)*(y 4) + (19/42:ℝ)*(y 5) + (19/56:ℝ)*(y 6) + (19/72:ℝ)*(y 7) + (19/90:ℝ)*(y 8) + (19/110:ℝ)*(y 9) + (19/132:ℝ)*(y 10) + (19/156:ℝ)*(y 11) + (19/182:ℝ)*(y 12) + (19/210:ℝ)*(y 13) + (19/240:ℝ)*(y 14) + (19/272:ℝ)*(y 15) + (19/306:ℝ)*(y 16) + (1/18:ℝ)*(y 17):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 17 (by simp)
    change v 18=subsetAvg univ 18 (fun T=>F (top c T)-B)+v 17 at H
    linarith only [H,w18,v17]
  have row3:-1*(F B) + 3*(x 0) + 2*(y 0)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 0)) (bounds 0 (mem_univ _)) muB (act 0)).2.2.2]
  have row6:-1*(y 0) + (y 1)≤0:=by
    have Q:(c 1:ℝ)≤c 0:=by exact_mod_cast sorted (by decide : (0:Fin 18)≤1)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row10:-1*(F B) + 3*(x 1) + 2*(y 1)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 1)) (bounds 1 (mem_univ _)) muB (act 1)).2.2.2]
  have row13:-1*(y 1) + (y 2)≤0:=by
    have Q:(c 2:ℝ)≤c 1:=by exact_mod_cast sorted (by decide : (1:Fin 18)≤2)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row14:-1*(F 0) + (x 2) + (y 2)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 2))]
  have row19:(x 2) + -1*(x 3)≤0:=by
    have Q:(c 3:ℝ)≤c 2:=by exact_mod_cast sorted (by decide : (2:Fin 18)≤3)
    dsimp [x,deficit]
    linarith only [max_le_max_right (F 0) Q]
  have row21:-1*(F 0) + (x 3) + (y 3)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 3))]
  have row26:(x 3) + -1*(x 4)≤0:=by
    have Q:(c 4:ℝ)≤c 3:=by exact_mod_cast sorted (by decide : (3:Fin 18)≤4)
    dsimp [x,deficit]
    linarith only [max_le_max_right (F 0) Q]
  have row28:-1*(F 0) + (x 4) + (y 4)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 4))]
  have row31:-1*(F B) + 3*(x 4) + 2*(y 4)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 4)) (bounds 4 (mem_univ _)) muB (act 4)).2.2.2]
  have row35:-1*(F 0) + (x 5) + (y 5)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 5))]
  have row38:-1*(F B) + 3*(x 5) + 2*(y 5)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 5)) (bounds 5 (mem_univ _)) muB (act 5)).2.2.2]
  have row42:-1*(F 0) + (x 6) + (y 6)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 6))]
  have row45:-1*(F B) + 3*(x 6) + 2*(y 6)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 6)) (bounds 6 (mem_univ _)) muB (act 6)).2.2.2]
  have row49:-1*(F 0) + (x 7) + (y 7)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 7))]
  have row51:-1*B + 2*(x 7) + (y 7)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 7)) (bounds 7 (mem_univ _)) muB (act 7)).2.2.1]
  have row52:-1*(F B) + 3*(x 7) + 2*(y 7)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 7)) (bounds 7 (mem_univ _)) muB (act 7)).2.2.2]
  have row57:-1*B + (F 0) + (x 8)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 8:ℝ)]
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
  have avgX:xAvg F B c univ=(1/18:ℝ)*(x 0) + (1/18:ℝ)*(x 1) + (1/18:ℝ)*(x 2) + (1/18:ℝ)*(x 3) + (1/18:ℝ)*(x 4) + (1/18:ℝ)*(x 5) + (1/18:ℝ)*(x 6) + (1/18:ℝ)*(x 7) + (1/18:ℝ)*(x 8) + (1/18:ℝ)*(x 9) + (1/18:ℝ)*(x 10) + (1/18:ℝ)*(x 11) + (1/18:ℝ)*(x 12) + (1/18:ℝ)*(x 13) + (1/18:ℝ)*(x 14) + (1/18:ℝ)*(x 15) + (1/18:ℝ)*(x 16) + (1/18:ℝ)*(x 17):=by
    unfold xAvg average
    simp only [card_univ,Fintype.card_fin]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 18)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17}:Finset (Fin 18))),Finset.sum_insert (by decide : (1:Fin 18)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17}:Finset (Fin 18))),Finset.sum_insert (by decide : (2:Fin 18)∉({3,4,5,6,7,8,9,10,11,12,13,14,15,16,17}:Finset (Fin 18))),Finset.sum_insert (by decide : (3:Fin 18)∉({4,5,6,7,8,9,10,11,12,13,14,15,16,17}:Finset (Fin 18))),Finset.sum_insert (by decide : (4:Fin 18)∉({5,6,7,8,9,10,11,12,13,14,15,16,17}:Finset (Fin 18))),Finset.sum_insert (by decide : (5:Fin 18)∉({6,7,8,9,10,11,12,13,14,15,16,17}:Finset (Fin 18))),Finset.sum_insert (by decide : (6:Fin 18)∉({7,8,9,10,11,12,13,14,15,16,17}:Finset (Fin 18))),Finset.sum_insert (by decide : (7:Fin 18)∉({8,9,10,11,12,13,14,15,16,17}:Finset (Fin 18))),Finset.sum_insert (by decide : (8:Fin 18)∉({9,10,11,12,13,14,15,16,17}:Finset (Fin 18))),Finset.sum_insert (by decide : (9:Fin 18)∉({10,11,12,13,14,15,16,17}:Finset (Fin 18))),Finset.sum_insert (by decide : (10:Fin 18)∉({11,12,13,14,15,16,17}:Finset (Fin 18))),Finset.sum_insert (by decide : (11:Fin 18)∉({12,13,14,15,16,17}:Finset (Fin 18))),Finset.sum_insert (by decide : (12:Fin 18)∉({13,14,15,16,17}:Finset (Fin 18))),Finset.sum_insert (by decide : (13:Fin 18)∉({14,15,16,17}:Finset (Fin 18))),Finset.sum_insert (by decide : (14:Fin 18)∉({15,16,17}:Finset (Fin 18))),Finset.sum_insert (by decide : (15:Fin 18)∉({16,17}:Finset (Fin 18))),Finset.sum_insert (by decide : (16:Fin 18)∉({17}:Finset (Fin 18))),Finset.sum_singleton]
    norm_num [x] <;> ring
  have row125:(-1/18:ℝ)*(y 0) + (-1/18:ℝ)*(y 1) + (-1/18:ℝ)*(y 2) + (-1/18:ℝ)*(y 3) + (-1/18:ℝ)*(y 4) + (-1/18:ℝ)*(y 5) + (-1/18:ℝ)*(y 6) + (-1/18:ℝ)*(y 7) + (-1/18:ℝ)*(y 8) + (-1/18:ℝ)*(y 9) + (-1/18:ℝ)*(y 10) + (-1/18:ℝ)*(y 11) + (-1/18:ℝ)*(y 12) + (-1/18:ℝ)*(y 13) + (-1/18:ℝ)*(y 14) + (-1/18:ℝ)*(y 15) + (-1/18:ℝ)*(y 16) + (-1/18:ℝ)*(y 17) + (g 1)≤0:=by
    have A:=averaged_G_le_V M 1
    change g 1≤v 1 at A
    rw [v1] at A
    linarith only [A]
  have row127:(-1/6:ℝ)*(y 0) + (-49/306:ℝ)*(y 1) + (-47/306:ℝ)*(y 2) + (-5/34:ℝ)*(y 3) + (-43/306:ℝ)*(y 4) + (-41/306:ℝ)*(y 5) + (-13/102:ℝ)*(y 6) + (-37/306:ℝ)*(y 7) + (-35/306:ℝ)*(y 8) + (-11/102:ℝ)*(y 9) + (-31/306:ℝ)*(y 10) + (-29/306:ℝ)*(y 11) + (-3/34:ℝ)*(y 12) + (-25/306:ℝ)*(y 13) + (-23/306:ℝ)*(y 14) + (-7/102:ℝ)*(y 15) + (-19/306:ℝ)*(y 16) + (-1/18:ℝ)*(y 17) + (g 2)≤0:=by
    have A:=averaged_G_le_V M 2
    change g 2≤v 2 at A
    rw [v2] at A
    linarith only [A]
  have row129:(-1/3:ℝ)*(y 0) + (-47/153:ℝ)*(y 1) + (-691/2448:ℝ)*(y 2) + (-211/816:ℝ)*(y 3) + (-17/72:ℝ)*(y 4) + (-263/1224:ℝ)*(y 5) + (-53/272:ℝ)*(y 6) + (-431/2448:ℝ)*(y 7) + (-97/612:ℝ)*(y 8) + (-29/204:ℝ)*(y 9) + (-311/2448:ℝ)*(y 10) + (-277/2448:ℝ)*(y 11) + (-41/408:ℝ)*(y 12) + (-109/1224:ℝ)*(y 13) + (-193/2448:ℝ)*(y 14) + (-19/272:ℝ)*(y 15) + (-19/306:ℝ)*(y 16) + (-1/18:ℝ)*(y 17) + (g 3)≤0:=by
    have A:=averaged_G_le_V M 3
    change g 3≤v 3 at A
    rw [v3] at A
    linarith only [A]
  have row131:(-5/9:ℝ)*(y 0) + (-25/51:ℝ)*(y 1) + (-1055/2448:ℝ)*(y 2) + (-4621/12240:ℝ)*(y 3) + (-2017/6120:ℝ)*(y 4) + (-39/136:ℝ)*(y 5) + (-203/816:ℝ)*(y 6) + (-31/144:ℝ)*(y 7) + (-569/3060:ℝ)*(y 8) + (-491/3060:ℝ)*(y 9) + (-113/816:ℝ)*(y 10) + (-293/2448:ℝ)*(y 11) + (-127/1224:ℝ)*(y 12) + (-553/6120:ℝ)*(y 13) + (-19/240:ℝ)*(y 14) + (-19/272:ℝ)*(y 15) + (-19/306:ℝ)*(y 16) + (-1/18:ℝ)*(y 17) + (g 4)≤0:=by
    have A:=averaged_G_le_V M 4
    change g 4≤v 4 at A
    rw [v4] at A
    linarith only [A]
  have row132:(-1/18:ℝ)*(x 0) + (-1/18:ℝ)*(x 1) + (-1/18:ℝ)*(x 2) + (-1/18:ℝ)*(x 3) + (-1/18:ℝ)*(x 4) + (-1/18:ℝ)*(x 5) + (-1/18:ℝ)*(x 6) + (-1/18:ℝ)*(x 7) + (-1/18:ℝ)*(x 8) + (-1/18:ℝ)*(x 9) + (-1/18:ℝ)*(x 10) + (-1/18:ℝ)*(x 11) + (-1/18:ℝ)*(x 12) + (-1/18:ℝ)*(x 13) + (-1/18:ℝ)*(x 14) + (-1/18:ℝ)*(x 15) + (-1/18:ℝ)*(x 16) + (-1/18:ℝ)*(x 17) + (g 5)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 5 (by decide) (by simp)
    change g 5≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row133:(-5/6:ℝ)*(y 0) + (-215/306:ℝ)*(y 1) + (-85/144:ℝ)*(y 2) + (-2017/4080:ℝ)*(y 3) + (-983/2380:ℝ)*(y 4) + (-41/119:ℝ)*(y 5) + (-547/1904:ℝ)*(y 6) + (-587/2448:ℝ)*(y 7) + (-307/1530:ℝ)*(y 8) + (-43/255:ℝ)*(y 9) + (-349/2448:ℝ)*(y 10) + (-2081/17136:ℝ)*(y 11) + (-149/1428:ℝ)*(y 12) + (-19/210:ℝ)*(y 13) + (-19/240:ℝ)*(y 14) + (-19/272:ℝ)*(y 15) + (-19/306:ℝ)*(y 16) + (-1/18:ℝ)*(y 17) + (g 5)≤0:=by
    have A:=averaged_G_le_V M 5
    change g 5≤v 5 at A
    rw [v5] at A
    linarith only [A]
  have row134:(-1/18:ℝ)*(x 0) + (-1/18:ℝ)*(x 1) + (-1/18:ℝ)*(x 2) + (-1/18:ℝ)*(x 3) + (-1/18:ℝ)*(x 4) + (-1/18:ℝ)*(x 5) + (-1/18:ℝ)*(x 6) + (-1/18:ℝ)*(x 7) + (-1/18:ℝ)*(x 8) + (-1/18:ℝ)*(x 9) + (-1/18:ℝ)*(x 10) + (-1/18:ℝ)*(x 11) + (-1/18:ℝ)*(x 12) + (-1/18:ℝ)*(x 13) + (-1/18:ℝ)*(x 14) + (-1/18:ℝ)*(x 15) + (-1/18:ℝ)*(x 16) + (-1/18:ℝ)*(x 17) + (g 6)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 6 (by decide) (by simp)
    change g 6≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row136:(-1/18:ℝ)*(x 0) + (-1/18:ℝ)*(x 1) + (-1/18:ℝ)*(x 2) + (-1/18:ℝ)*(x 3) + (-1/18:ℝ)*(x 4) + (-1/18:ℝ)*(x 5) + (-1/18:ℝ)*(x 6) + (-1/18:ℝ)*(x 7) + (-1/18:ℝ)*(x 8) + (-1/18:ℝ)*(x 9) + (-1/18:ℝ)*(x 10) + (-1/18:ℝ)*(x 11) + (-1/18:ℝ)*(x 12) + (-1/18:ℝ)*(x 13) + (-1/18:ℝ)*(x 14) + (-1/18:ℝ)*(x 15) + (-1/18:ℝ)*(x 16) + (-1/18:ℝ)*(x 17) + (g 7)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 7 (by decide) (by simp)
    change g 7≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row138:(-1/18:ℝ)*(x 0) + (-1/18:ℝ)*(x 1) + (-1/18:ℝ)*(x 2) + (-1/18:ℝ)*(x 3) + (-1/18:ℝ)*(x 4) + (-1/18:ℝ)*(x 5) + (-1/18:ℝ)*(x 6) + (-1/18:ℝ)*(x 7) + (-1/18:ℝ)*(x 8) + (-1/18:ℝ)*(x 9) + (-1/18:ℝ)*(x 10) + (-1/18:ℝ)*(x 11) + (-1/18:ℝ)*(x 12) + (-1/18:ℝ)*(x 13) + (-1/18:ℝ)*(x 14) + (-1/18:ℝ)*(x 15) + (-1/18:ℝ)*(x 16) + (-1/18:ℝ)*(x 17) + (g 8)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 8 (by decide) (by simp)
    change g 8≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row140:(-1/18:ℝ)*(x 0) + (-1/18:ℝ)*(x 1) + (-1/18:ℝ)*(x 2) + (-1/18:ℝ)*(x 3) + (-1/18:ℝ)*(x 4) + (-1/18:ℝ)*(x 5) + (-1/18:ℝ)*(x 6) + (-1/18:ℝ)*(x 7) + (-1/18:ℝ)*(x 8) + (-1/18:ℝ)*(x 9) + (-1/18:ℝ)*(x 10) + (-1/18:ℝ)*(x 11) + (-1/18:ℝ)*(x 12) + (-1/18:ℝ)*(x 13) + (-1/18:ℝ)*(x 14) + (-1/18:ℝ)*(x 15) + (-1/18:ℝ)*(x 16) + (-1/18:ℝ)*(x 17) + (g 9)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 9 (by decide) (by simp)
    change g 9≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row142:(-1/18:ℝ)*(x 0) + (-1/18:ℝ)*(x 1) + (-1/18:ℝ)*(x 2) + (-1/18:ℝ)*(x 3) + (-1/18:ℝ)*(x 4) + (-1/18:ℝ)*(x 5) + (-1/18:ℝ)*(x 6) + (-1/18:ℝ)*(x 7) + (-1/18:ℝ)*(x 8) + (-1/18:ℝ)*(x 9) + (-1/18:ℝ)*(x 10) + (-1/18:ℝ)*(x 11) + (-1/18:ℝ)*(x 12) + (-1/18:ℝ)*(x 13) + (-1/18:ℝ)*(x 14) + (-1/18:ℝ)*(x 15) + (-1/18:ℝ)*(x 16) + (-1/18:ℝ)*(x 17) + (g 10)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 10 (by decide) (by simp)
    change g 10≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row144:(-1/18:ℝ)*(x 0) + (-1/18:ℝ)*(x 1) + (-1/18:ℝ)*(x 2) + (-1/18:ℝ)*(x 3) + (-1/18:ℝ)*(x 4) + (-1/18:ℝ)*(x 5) + (-1/18:ℝ)*(x 6) + (-1/18:ℝ)*(x 7) + (-1/18:ℝ)*(x 8) + (-1/18:ℝ)*(x 9) + (-1/18:ℝ)*(x 10) + (-1/18:ℝ)*(x 11) + (-1/18:ℝ)*(x 12) + (-1/18:ℝ)*(x 13) + (-1/18:ℝ)*(x 14) + (-1/18:ℝ)*(x 15) + (-1/18:ℝ)*(x 16) + (-1/18:ℝ)*(x 17) + (g 11)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 11 (by decide) (by simp)
    change g 11≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row146:(-1/18:ℝ)*(x 0) + (-1/18:ℝ)*(x 1) + (-1/18:ℝ)*(x 2) + (-1/18:ℝ)*(x 3) + (-1/18:ℝ)*(x 4) + (-1/18:ℝ)*(x 5) + (-1/18:ℝ)*(x 6) + (-1/18:ℝ)*(x 7) + (-1/18:ℝ)*(x 8) + (-1/18:ℝ)*(x 9) + (-1/18:ℝ)*(x 10) + (-1/18:ℝ)*(x 11) + (-1/18:ℝ)*(x 12) + (-1/18:ℝ)*(x 13) + (-1/18:ℝ)*(x 14) + (-1/18:ℝ)*(x 15) + (-1/18:ℝ)*(x 16) + (-1/18:ℝ)*(x 17) + (g 12)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 12 (by decide) (by simp)
    change g 12≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row148:(-1/18:ℝ)*(x 0) + (-1/18:ℝ)*(x 1) + (-1/18:ℝ)*(x 2) + (-1/18:ℝ)*(x 3) + (-1/18:ℝ)*(x 4) + (-1/18:ℝ)*(x 5) + (-1/18:ℝ)*(x 6) + (-1/18:ℝ)*(x 7) + (-1/18:ℝ)*(x 8) + (-1/18:ℝ)*(x 9) + (-1/18:ℝ)*(x 10) + (-1/18:ℝ)*(x 11) + (-1/18:ℝ)*(x 12) + (-1/18:ℝ)*(x 13) + (-1/18:ℝ)*(x 14) + (-1/18:ℝ)*(x 15) + (-1/18:ℝ)*(x 16) + (-1/18:ℝ)*(x 17) + (g 13)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 13 (by decide) (by simp)
    change g 13≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row150:(-1/18:ℝ)*(x 0) + (-1/18:ℝ)*(x 1) + (-1/18:ℝ)*(x 2) + (-1/18:ℝ)*(x 3) + (-1/18:ℝ)*(x 4) + (-1/18:ℝ)*(x 5) + (-1/18:ℝ)*(x 6) + (-1/18:ℝ)*(x 7) + (-1/18:ℝ)*(x 8) + (-1/18:ℝ)*(x 9) + (-1/18:ℝ)*(x 10) + (-1/18:ℝ)*(x 11) + (-1/18:ℝ)*(x 12) + (-1/18:ℝ)*(x 13) + (-1/18:ℝ)*(x 14) + (-1/18:ℝ)*(x 15) + (-1/18:ℝ)*(x 16) + (-1/18:ℝ)*(x 17) + (g 14)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 14 (by decide) (by simp)
    change g 14≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row152:(-1/18:ℝ)*(x 0) + (-1/18:ℝ)*(x 1) + (-1/18:ℝ)*(x 2) + (-1/18:ℝ)*(x 3) + (-1/18:ℝ)*(x 4) + (-1/18:ℝ)*(x 5) + (-1/18:ℝ)*(x 6) + (-1/18:ℝ)*(x 7) + (-1/18:ℝ)*(x 8) + (-1/18:ℝ)*(x 9) + (-1/18:ℝ)*(x 10) + (-1/18:ℝ)*(x 11) + (-1/18:ℝ)*(x 12) + (-1/18:ℝ)*(x 13) + (-1/18:ℝ)*(x 14) + (-1/18:ℝ)*(x 15) + (-1/18:ℝ)*(x 16) + (-1/18:ℝ)*(x 17) + (g 15)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 15 (by decide) (by simp)
    change g 15≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row154:(-1/18:ℝ)*(x 0) + (-1/18:ℝ)*(x 1) + (-1/18:ℝ)*(x 2) + (-1/18:ℝ)*(x 3) + (-1/18:ℝ)*(x 4) + (-1/18:ℝ)*(x 5) + (-1/18:ℝ)*(x 6) + (-1/18:ℝ)*(x 7) + (-1/18:ℝ)*(x 8) + (-1/18:ℝ)*(x 9) + (-1/18:ℝ)*(x 10) + (-1/18:ℝ)*(x 11) + (-1/18:ℝ)*(x 12) + (-1/18:ℝ)*(x 13) + (-1/18:ℝ)*(x 14) + (-1/18:ℝ)*(x 15) + (-1/18:ℝ)*(x 16) + (-1/18:ℝ)*(x 17) + (g 16)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 16 (by decide) (by simp)
    change g 16≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row156:(-1/18:ℝ)*(x 0) + (-1/18:ℝ)*(x 1) + (-1/18:ℝ)*(x 2) + (-1/18:ℝ)*(x 3) + (-1/18:ℝ)*(x 4) + (-1/18:ℝ)*(x 5) + (-1/18:ℝ)*(x 6) + (-1/18:ℝ)*(x 7) + (-1/18:ℝ)*(x 8) + (-1/18:ℝ)*(x 9) + (-1/18:ℝ)*(x 10) + (-1/18:ℝ)*(x 11) + (-1/18:ℝ)*(x 12) + (-1/18:ℝ)*(x 13) + (-1/18:ℝ)*(x 14) + (-1/18:ℝ)*(x 15) + (-1/18:ℝ)*(x 16) + (-1/18:ℝ)*(x 17) + (g 17)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 17 (by decide) (by simp)
    change g 17≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row158:(-1/18:ℝ)*(x 0) + (-1/18:ℝ)*(x 1) + (-1/18:ℝ)*(x 2) + (-1/18:ℝ)*(x 3) + (-1/18:ℝ)*(x 4) + (-1/18:ℝ)*(x 5) + (-1/18:ℝ)*(x 6) + (-1/18:ℝ)*(x 7) + (-1/18:ℝ)*(x 8) + (-1/18:ℝ)*(x 9) + (-1/18:ℝ)*(x 10) + (-1/18:ℝ)*(x 11) + (-1/18:ℝ)*(x 12) + (-1/18:ℝ)*(x 13) + (-1/18:ℝ)*(x 14) + (-1/18:ℝ)*(x 15) + (-1/18:ℝ)*(x 16) + (-1/18:ℝ)*(x 17) + (g 18)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 18 (by decide) (by simp)
    change g 18≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have cert:=avg_active_18_dual B (F B) (F 0) x y g row3 row6 row10 row13 row14 row19 row21 row26 row28 row31 row35 row38 row42 row45 row49 row51 row52 row57 row59 row64 row66 row71 row73 row78 row80 row85 row87 row92 row94 row99 row101 row106 row108 row113 row115 row120 row122 row125 row127 row129 row131 row132 row133 row134 row136 row138 row140 row142 row144 row146 row148 row150 row152 row154 row156 row158
  have E:=averaged_E_sum M muB 18 (by simp)
  have D:=averaged_D_sum M hF muB bounds 18 (by simp)
  have eFull:subsetAvg (univ:Finset (Fin 18)) 18 (subsetE M)=subsetE M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 18)) (subsetE M)
  have dFull:subsetAvg (univ:Finset (Fin 18)) 18 (subsetD M)=subsetD M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 18)) (subsetD M)
  rw [eFull] at E
  rw [dFull] at D
  change subsetE M univ=∑ j∈range 18,v (j+1) at E
  change subsetD M univ=∑ j∈range 18,g (j+1) at D
  simp only [sum_range_succ,sum_range_zero,zero_add] at E D
  rw [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18] at E
  unfold subsetE base at E
  unfold subsetD at D
  norm_num at E D
  linarith only [E,D,cert]

#print axioms avg_active_18_dual
#print axioms average_exact_active_18_sorted
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

theorem active_18_exact_bound (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)(card:S.card=18)
    (active:∀ i∈S,B≤F (c i)):
    5411*M.RB S≤5491*M.HB S:=by
  obtain ⟨v,hv,sort⟩:=descending_enumeration c 18 S card
  have vu:(univ:Finset (Fin 18)).map v⊆U:=by rw [hv]; exact hs
  let Q:=restrictRecurrences M v vu
  have vb:∀ i∈(univ:Finset (Fin 18)),((c∘v) i:ℝ)≤B:=by
    intro i hi
    apply bounds (v i);apply hs
    rw [←hv];exact mem_map.mpr ⟨i,hi,rfl⟩
  have va:∀ i:Fin 18, B≤F ((c∘v) i):=by
    intro i;apply active (v i);rw [←hv];exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have H:=average_exact_active_18_sorted Q hF muB vb va sort
  change 5411*M.RB (univ.map v)≤5491*M.HB (univ.map v) at H
  rwa [hv] at H

theorem active_18_pruned_bound (M:Recurrences F c B U)(hF:StageShape F)
    (B0:0≤B)(bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)
    (card:(activeSet F B c S).card=18):
    5411*M.RB S≤5491*M.HB S:=by
  rcases le_or_gt B (F 0) with h|h
  · have E:=high_mean_full_eq M hF h bounds S hs
    have H:=B0.trans (hb_ge M hF S hs)
    linarith only [E,H]
  · have R:=rb_eq_prune M hF S hs
    have H:=hb_ge_prune M hF bounds S hs
    have A:=active_18_exact_bound M hF h.le bounds (activeSet F B c S) ((active_subset S).trans hs) card
      (fun i hi=>(active_mem S i).mp hi |>.2)
    linarith only [R,H,A]

theorem actual_integrable_18_active {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x→(c i:ℝ)≤(c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let G:=oneRandomStages F c x
    (activeSet F B c U).card=18 → 5411*revealedOrder G≤5491*hiddenOrder G:=by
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
  have H:=active_18_pruned_bound Q shape (NNReal.coe_nonneg _) ub U Subset.rfl card
  change 5411*revTest G id (insert b (insert x U))≤5491*hidSet G (insert b (insert x U)) at H
  have E:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by
    ext i; simp [U];tauto
  rw [E] at H
  change 5411*revealedOrder G≤5491*hiddenOrder G
  simpa [revTest,hidSet,revealedOrder,hiddenOrder] using H

#print axioms active_18_exact_bound
#print axioms active_18_pruned_bound
#print axioms actual_integrable_18_active


end
end HeterogeneousSure
end OrderValue
