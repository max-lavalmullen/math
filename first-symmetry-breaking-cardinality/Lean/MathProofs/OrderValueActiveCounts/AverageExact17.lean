import MathProofs.OrderValueActiveCounts.AverageDual17
import MathProofs.OrderValueActiveCounts.AverageWeights17
import MathProofs.OrderValueActiveCounts.AverageActiveRecurrences
import MathProofs.OrderValueActiveCounts.SortedRecurrences
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0

/-- Same sharp bound from subset-cardinality averages. -/
theorem average_exact_active_17_sorted {F:ℝ→ℝ}{c:Fin 17→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 17)),(c i:ℝ)≤B)
    (act:∀ i:Fin 17, B≤F (c i))(sorted:Antitone c):
    1622*M.RB univ≤1647*M.HB univ:=by
  let x:Fin 17→ℝ:=fun i=>deficit F B (c i)
  let y:Fin 17→ℝ:=fun i=>surplus F B (c i)
  let g:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetG M)
  let v:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetV M)
  have v0:v 0=0:=by
    simp [v,subsetAvg_zero,subsetV_empty M muB]
  have enum:(univ:Finset (Fin 17))=({0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17)):=by decide
  have w1:subsetAvg (univ:Finset (Fin 17)) 1 (fun T=>F (top c T)-B)=(1/17:ℝ)*(y 0) + (1/17:ℝ)*(y 1) + (1/17:ℝ)*(y 2) + (1/17:ℝ)*(y 3) + (1/17:ℝ)*(y 4) + (1/17:ℝ)*(y 5) + (1/17:ℝ)*(y 6) + (1/17:ℝ)*(y 7) + (1/17:ℝ)*(y 8) + (1/17:ℝ)*(y 9) + (1/17:ℝ)*(y 10) + (1/17:ℝ)*(y 11) + (1/17:ℝ)*(y 12) + (1/17:ℝ)*(y 13) + (1/17:ℝ)*(y 14) + (1/17:ℝ)*(y 15) + (1/17:ℝ)*(y 16):=by
    rw [averaged_rank_max c sorted F B 0]
    change (∑ i:Fin 17, ((17-1-i.val).choose 0:ℝ)*y i)/(Nat.choose 17 1:ℝ)=_
    exact rank_weights_17_1 y
  have v1:v 1=(1/17:ℝ)*(y 0) + (1/17:ℝ)*(y 1) + (1/17:ℝ)*(y 2) + (1/17:ℝ)*(y 3) + (1/17:ℝ)*(y 4) + (1/17:ℝ)*(y 5) + (1/17:ℝ)*(y 6) + (1/17:ℝ)*(y 7) + (1/17:ℝ)*(y 8) + (1/17:ℝ)*(y 9) + (1/17:ℝ)*(y 10) + (1/17:ℝ)*(y 11) + (1/17:ℝ)*(y 12) + (1/17:ℝ)*(y 13) + (1/17:ℝ)*(y 14) + (1/17:ℝ)*(y 15) + (1/17:ℝ)*(y 16):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 0 (by simp)
    change v 1=subsetAvg univ 1 (fun T=>F (top c T)-B)+v 0 at H
    linarith only [H,w1,v0]
  have w2:subsetAvg (univ:Finset (Fin 17)) 2 (fun T=>F (top c T)-B)=(2/17:ℝ)*(y 0) + (15/136:ℝ)*(y 1) + (7/68:ℝ)*(y 2) + (13/136:ℝ)*(y 3) + (3/34:ℝ)*(y 4) + (11/136:ℝ)*(y 5) + (5/68:ℝ)*(y 6) + (9/136:ℝ)*(y 7) + (1/17:ℝ)*(y 8) + (7/136:ℝ)*(y 9) + (3/68:ℝ)*(y 10) + (5/136:ℝ)*(y 11) + (1/34:ℝ)*(y 12) + (3/136:ℝ)*(y 13) + (1/68:ℝ)*(y 14) + (1/136:ℝ)*(y 15):=by
    rw [averaged_rank_max c sorted F B 1]
    change (∑ i:Fin 17, ((17-1-i.val).choose 1:ℝ)*y i)/(Nat.choose 17 2:ℝ)=_
    exact rank_weights_17_2 y
  have v2:v 2=(3/17:ℝ)*(y 0) + (23/136:ℝ)*(y 1) + (11/68:ℝ)*(y 2) + (21/136:ℝ)*(y 3) + (5/34:ℝ)*(y 4) + (19/136:ℝ)*(y 5) + (9/68:ℝ)*(y 6) + (1/8:ℝ)*(y 7) + (2/17:ℝ)*(y 8) + (15/136:ℝ)*(y 9) + (7/68:ℝ)*(y 10) + (13/136:ℝ)*(y 11) + (3/34:ℝ)*(y 12) + (11/136:ℝ)*(y 13) + (5/68:ℝ)*(y 14) + (9/136:ℝ)*(y 15) + (1/17:ℝ)*(y 16):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 1 (by simp)
    change v 2=subsetAvg univ 2 (fun T=>F (top c T)-B)+v 1 at H
    linarith only [H,w2,v1]
  have w3:subsetAvg (univ:Finset (Fin 17)) 3 (fun T=>F (top c T)-B)=(3/17:ℝ)*(y 0) + (21/136:ℝ)*(y 1) + (91/680:ℝ)*(y 2) + (39/340:ℝ)*(y 3) + (33/340:ℝ)*(y 4) + (11/136:ℝ)*(y 5) + (9/136:ℝ)*(y 6) + (9/170:ℝ)*(y 7) + (7/170:ℝ)*(y 8) + (21/680:ℝ)*(y 9) + (3/136:ℝ)*(y 10) + (1/68:ℝ)*(y 11) + (3/340:ℝ)*(y 12) + (3/680:ℝ)*(y 13) + (1/680:ℝ)*(y 14):=by
    rw [averaged_rank_max c sorted F B 2]
    change (∑ i:Fin 17, ((17-1-i.val).choose 2:ℝ)*y i)/(Nat.choose 17 3:ℝ)=_
    exact rank_weights_17_3 y
  have v3:v 3=(6/17:ℝ)*(y 0) + (11/34:ℝ)*(y 1) + (201/680:ℝ)*(y 2) + (183/680:ℝ)*(y 3) + (83/340:ℝ)*(y 4) + (15/68:ℝ)*(y 5) + (27/136:ℝ)*(y 6) + (121/680:ℝ)*(y 7) + (27/170:ℝ)*(y 8) + (12/85:ℝ)*(y 9) + (1/8:ℝ)*(y 10) + (15/136:ℝ)*(y 11) + (33/340:ℝ)*(y 12) + (29/340:ℝ)*(y 13) + (3/40:ℝ)*(y 14) + (9/136:ℝ)*(y 15) + (1/17:ℝ)*(y 16):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 2 (by simp)
    change v 3=subsetAvg univ 3 (fun T=>F (top c T)-B)+v 2 at H
    linarith only [H,w3,v2]
  have w4:subsetAvg (univ:Finset (Fin 17)) 4 (fun T=>F (top c T)-B)=(4/17:ℝ)*(y 0) + (13/68:ℝ)*(y 1) + (13/85:ℝ)*(y 2) + (143/1190:ℝ)*(y 3) + (11/119:ℝ)*(y 4) + (33/476:ℝ)*(y 5) + (6/119:ℝ)*(y 6) + (3/85:ℝ)*(y 7) + (2/85:ℝ)*(y 8) + (1/68:ℝ)*(y 9) + (1/119:ℝ)*(y 10) + (1/238:ℝ)*(y 11) + (1/595:ℝ)*(y 12) + (1/2380:ℝ)*(y 13):=by
    rw [averaged_rank_max c sorted F B 3]
    change (∑ i:Fin 17, ((17-1-i.val).choose 3:ℝ)*y i)/(Nat.choose 17 4:ℝ)=_
    exact rank_weights_17_4 y
  have v4:v 4=(10/17:ℝ)*(y 0) + (35/68:ℝ)*(y 1) + (61/136:ℝ)*(y 2) + (109/280:ℝ)*(y 3) + (801/2380:ℝ)*(y 4) + (69/238:ℝ)*(y 5) + (237/952:ℝ)*(y 6) + (29/136:ℝ)*(y 7) + (31/170:ℝ)*(y 8) + (53/340:ℝ)*(y 9) + (127/952:ℝ)*(y 10) + (109/952:ℝ)*(y 11) + (47/476:ℝ)*(y 12) + (3/35:ℝ)*(y 13) + (3/40:ℝ)*(y 14) + (9/136:ℝ)*(y 15) + (1/17:ℝ)*(y 16):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 3 (by simp)
    change v 4=subsetAvg univ 4 (fun T=>F (top c T)-B)+v 3 at H
    linarith only [H,w4,v3]
  have w5:subsetAvg (univ:Finset (Fin 17)) 5 (fun T=>F (top c T)-B)=(5/17:ℝ)*(y 0) + (15/68:ℝ)*(y 1) + (11/68:ℝ)*(y 2) + (55/476:ℝ)*(y 3) + (495/6188:ℝ)*(y 4) + (165/3094:ℝ)*(y 5) + (15/442:ℝ)*(y 6) + (9/442:ℝ)*(y 7) + (5/442:ℝ)*(y 8) + (5/884:ℝ)*(y 9) + (15/6188:ℝ)*(y 10) + (5/6188:ℝ)*(y 11) + (1/6188:ℝ)*(y 12):=by
    rw [averaged_rank_max c sorted F B 4]
    change (∑ i:Fin 17, ((17-1-i.val).choose 4:ℝ)*y i)/(Nat.choose 17 5:ℝ)=_
    exact rank_weights_17_5 y
  have v5:v 5=(15/17:ℝ)*(y 0) + (25/34:ℝ)*(y 1) + (83/136:ℝ)*(y 2) + (2403/4760:ℝ)*(y 3) + (3222/7735:ℝ)*(y 4) + (531/1547:ℝ)*(y 5) + (3501/12376:ℝ)*(y 6) + (413/1768:ℝ)*(y 7) + (214/1105:ℝ)*(y 8) + (21/130:ℝ)*(y 9) + (1681/12376:ℝ)*(y 10) + (1427/12376:ℝ)*(y 11) + (9/91:ℝ)*(y 12) + (3/35:ℝ)*(y 13) + (3/40:ℝ)*(y 14) + (9/136:ℝ)*(y 15) + (1/17:ℝ)*(y 16):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 4 (by simp)
    change v 5=subsetAvg univ 5 (fun T=>F (top c T)-B)+v 4 at H
    linarith only [H,w5,v4]
  have w6:subsetAvg (univ:Finset (Fin 17)) 6 (fun T=>F (top c T)-B)=(6/17:ℝ)*(y 0) + (33/136:ℝ)*(y 1) + (11/68:ℝ)*(y 2) + (99/952:ℝ)*(y 3) + (99/1547:ℝ)*(y 4) + (33/884:ℝ)*(y 5) + (9/442:ℝ)*(y 6) + (9/884:ℝ)*(y 7) + (1/221:ℝ)*(y 8) + (3/1768:ℝ)*(y 9) + (3/6188:ℝ)*(y 10) + (1/12376:ℝ)*(y 11):=by
    rw [averaged_rank_max c sorted F B 5]
    change (∑ i:Fin 17, ((17-1-i.val).choose 5:ℝ)*y i)/(Nat.choose 17 6:ℝ)=_
    exact rank_weights_17_6 y
  have v6:v 6=(21/17:ℝ)*(y 0) + (133/136:ℝ)*(y 1) + (105/136:ℝ)*(y 2) + (207/340:ℝ)*(y 3) + (531/1105:ℝ)*(y 4) + (2355/6188:ℝ)*(y 5) + (3753/12376:ℝ)*(y 6) + (431/1768:ℝ)*(y 7) + (219/1105:ℝ)*(y 8) + (111/680:ℝ)*(y 9) + (241/1768:ℝ)*(y 10) + (3/26:ℝ)*(y 11) + (9/91:ℝ)*(y 12) + (3/35:ℝ)*(y 13) + (3/40:ℝ)*(y 14) + (9/136:ℝ)*(y 15) + (1/17:ℝ)*(y 16):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 5 (by simp)
    change v 6=subsetAvg univ 6 (fun T=>F (top c T)-B)+v 5 at H
    linarith only [H,w6,v5]
  have w7:subsetAvg (univ:Finset (Fin 17)) 7 (fun T=>F (top c T)-B)=(7/17:ℝ)*(y 0) + (35/136:ℝ)*(y 1) + (21/136:ℝ)*(y 2) + (3/34:ℝ)*(y 3) + (21/442:ℝ)*(y 4) + (21/884:ℝ)*(y 5) + (105/9724:ℝ)*(y 6) + (21/4862:ℝ)*(y 7) + (7/4862:ℝ)*(y 8) + (7/19448:ℝ)*(y 9) + (1/19448:ℝ)*(y 10):=by
    rw [averaged_rank_max c sorted F B 6]
    change (∑ i:Fin 17, ((17-1-i.val).choose 6:ℝ)*y i)/(Nat.choose 17 7:ℝ)=_
    exact rank_weights_17_7 y
  have v7:v 7=(28/17:ℝ)*(y 0) + (21/17:ℝ)*(y 1) + (63/68:ℝ)*(y 2) + (237/340:ℝ)*(y 3) + (1167/2210:ℝ)*(y 4) + (1251/3094:ℝ)*(y 5) + (42753/136136:ℝ)*(y 6) + (4825/19448:ℝ)*(y 7) + (4853/24310:ℝ)*(y 8) + (3977/24310:ℝ)*(y 9) + (3/22:ℝ)*(y 10) + (3/26:ℝ)*(y 11) + (9/91:ℝ)*(y 12) + (3/35:ℝ)*(y 13) + (3/40:ℝ)*(y 14) + (9/136:ℝ)*(y 15) + (1/17:ℝ)*(y 16):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 6 (by simp)
    change v 7=subsetAvg univ 7 (fun T=>F (top c T)-B)+v 6 at H
    linarith only [H,w7,v6]
  have w8:subsetAvg (univ:Finset (Fin 17)) 8 (fun T=>F (top c T)-B)=(8/17:ℝ)*(y 0) + (9/34:ℝ)*(y 1) + (12/85:ℝ)*(y 2) + (6/85:ℝ)*(y 3) + (36/1105:ℝ)*(y 4) + (3/221:ℝ)*(y 5) + (12/2431:ℝ)*(y 6) + (18/12155:ℝ)*(y 7) + (4/12155:ℝ)*(y 8) + (1/24310:ℝ)*(y 9):=by
    rw [averaged_rank_max c sorted F B 7]
    change (∑ i:Fin 17, ((17-1-i.val).choose 7:ℝ)*y i)/(Nat.choose 17 8:ℝ)=_
    exact rank_weights_17_8 y
  have v8:v 8=(36/17:ℝ)*(y 0) + (3/2:ℝ)*(y 1) + (363/340:ℝ)*(y 2) + (261/340:ℝ)*(y 3) + (1239/2210:ℝ)*(y 4) + (1293/3094:ℝ)*(y 5) + (43425/136136:ℝ)*(y 6) + (24269/97240:ℝ)*(y 7) + (4861/24310:ℝ)*(y 8) + (9/55:ℝ)*(y 9) + (3/22:ℝ)*(y 10) + (3/26:ℝ)*(y 11) + (9/91:ℝ)*(y 12) + (3/35:ℝ)*(y 13) + (3/40:ℝ)*(y 14) + (9/136:ℝ)*(y 15) + (1/17:ℝ)*(y 16):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 7 (by simp)
    change v 8=subsetAvg univ 8 (fun T=>F (top c T)-B)+v 7 at H
    linarith only [H,w8,v7]
  have w9:subsetAvg (univ:Finset (Fin 17)) 9 (fun T=>F (top c T)-B)=(9/17:ℝ)*(y 0) + (9/34:ℝ)*(y 1) + (21/170:ℝ)*(y 2) + (9/170:ℝ)*(y 3) + (9/442:ℝ)*(y 4) + (3/442:ℝ)*(y 5) + (9/4862:ℝ)*(y 6) + (9/24310:ℝ)*(y 7) + (1/24310:ℝ)*(y 8):=by
    rw [averaged_rank_max c sorted F B 8]
    change (∑ i:Fin 17, ((17-1-i.val).choose 8:ℝ)*y i)/(Nat.choose 17 9:ℝ)=_
    exact rank_weights_17_9 y
  have v9:v 9=(45/17:ℝ)*(y 0) + (30/17:ℝ)*(y 1) + (81/68:ℝ)*(y 2) + (279/340:ℝ)*(y 3) + (642/1105:ℝ)*(y 4) + (657/1547:ℝ)*(y 5) + (43677/136136:ℝ)*(y 6) + (4861/19448:ℝ)*(y 7) + (1/5:ℝ)*(y 8) + (9/55:ℝ)*(y 9) + (3/22:ℝ)*(y 10) + (3/26:ℝ)*(y 11) + (9/91:ℝ)*(y 12) + (3/35:ℝ)*(y 13) + (3/40:ℝ)*(y 14) + (9/136:ℝ)*(y 15) + (1/17:ℝ)*(y 16):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 8 (by simp)
    change v 9=subsetAvg univ 9 (fun T=>F (top c T)-B)+v 8 at H
    linarith only [H,w9,v8]
  have w10:subsetAvg (univ:Finset (Fin 17)) 10 (fun T=>F (top c T)-B)=(10/17:ℝ)*(y 0) + (35/136:ℝ)*(y 1) + (7/68:ℝ)*(y 2) + (5/136:ℝ)*(y 3) + (5/442:ℝ)*(y 4) + (5/1768:ℝ)*(y 5) + (5/9724:ℝ)*(y 6) + (1/19448:ℝ)*(y 7):=by
    rw [averaged_rank_max c sorted F B 9]
    change (∑ i:Fin 17, ((17-1-i.val).choose 9:ℝ)*y i)/(Nat.choose 17 10:ℝ)=_
    exact rank_weights_17_10 y
  have v10:v 10=(55/17:ℝ)*(y 0) + (275/136:ℝ)*(y 1) + (22/17:ℝ)*(y 2) + (583/680:ℝ)*(y 3) + (77/130:ℝ)*(y 4) + (407/952:ℝ)*(y 5) + (3977/12376:ℝ)*(y 6) + (1/4:ℝ)*(y 7) + (1/5:ℝ)*(y 8) + (9/55:ℝ)*(y 9) + (3/22:ℝ)*(y 10) + (3/26:ℝ)*(y 11) + (9/91:ℝ)*(y 12) + (3/35:ℝ)*(y 13) + (3/40:ℝ)*(y 14) + (9/136:ℝ)*(y 15) + (1/17:ℝ)*(y 16):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 9 (by simp)
    change v 10=subsetAvg univ 10 (fun T=>F (top c T)-B)+v 9 at H
    linarith only [H,w10,v9]
  have w11:subsetAvg (univ:Finset (Fin 17)) 11 (fun T=>F (top c T)-B)=(11/17:ℝ)*(y 0) + (33/136:ℝ)*(y 1) + (11/136:ℝ)*(y 2) + (11/476:ℝ)*(y 3) + (33/6188:ℝ)*(y 4) + (11/12376:ℝ)*(y 5) + (1/12376:ℝ)*(y 6):=by
    rw [averaged_rank_max c sorted F B 10]
    change (∑ i:Fin 17, ((17-1-i.val).choose 10:ℝ)*y i)/(Nat.choose 17 11:ℝ)=_
    exact rank_weights_17_11 y
  have v11:v 11=(66/17:ℝ)*(y 0) + (77/34:ℝ)*(y 1) + (11/8:ℝ)*(y 2) + (4191/4760:ℝ)*(y 3) + (18491/30940:ℝ)*(y 4) + (2651/6188:ℝ)*(y 5) + (9/28:ℝ)*(y 6) + (1/4:ℝ)*(y 7) + (1/5:ℝ)*(y 8) + (9/55:ℝ)*(y 9) + (3/22:ℝ)*(y 10) + (3/26:ℝ)*(y 11) + (9/91:ℝ)*(y 12) + (3/35:ℝ)*(y 13) + (3/40:ℝ)*(y 14) + (9/136:ℝ)*(y 15) + (1/17:ℝ)*(y 16):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 10 (by simp)
    change v 11=subsetAvg univ 11 (fun T=>F (top c T)-B)+v 10 at H
    linarith only [H,w11,v10]
  have w12:subsetAvg (univ:Finset (Fin 17)) 12 (fun T=>F (top c T)-B)=(12/17:ℝ)*(y 0) + (15/68:ℝ)*(y 1) + (1/17:ℝ)*(y 2) + (3/238:ℝ)*(y 3) + (3/1547:ℝ)*(y 4) + (1/6188:ℝ)*(y 5):=by
    rw [averaged_rank_max c sorted F B 11]
    change (∑ i:Fin 17, ((17-1-i.val).choose 11:ℝ)*y i)/(Nat.choose 17 12:ℝ)=_
    exact rank_weights_17_12 y
  have v12:v 12=(78/17:ℝ)*(y 0) + (169/68:ℝ)*(y 1) + (195/136:ℝ)*(y 2) + (4251/4760:ℝ)*(y 3) + (1427/2380:ℝ)*(y 4) + (3/7:ℝ)*(y 5) + (9/28:ℝ)*(y 6) + (1/4:ℝ)*(y 7) + (1/5:ℝ)*(y 8) + (9/55:ℝ)*(y 9) + (3/22:ℝ)*(y 10) + (3/26:ℝ)*(y 11) + (9/91:ℝ)*(y 12) + (3/35:ℝ)*(y 13) + (3/40:ℝ)*(y 14) + (9/136:ℝ)*(y 15) + (1/17:ℝ)*(y 16):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 11 (by simp)
    change v 12=subsetAvg univ 12 (fun T=>F (top c T)-B)+v 11 at H
    linarith only [H,w12,v11]
  have w13:subsetAvg (univ:Finset (Fin 17)) 13 (fun T=>F (top c T)-B)=(13/17:ℝ)*(y 0) + (13/68:ℝ)*(y 1) + (13/340:ℝ)*(y 2) + (13/2380:ℝ)*(y 3) + (1/2380:ℝ)*(y 4):=by
    rw [averaged_rank_max c sorted F B 12]
    change (∑ i:Fin 17, ((17-1-i.val).choose 12:ℝ)*y i)/(Nat.choose 17 13:ℝ)=_
    exact rank_weights_17_13 y
  have v13:v 13=(91/17:ℝ)*(y 0) + (91/34:ℝ)*(y 1) + (1001/680:ℝ)*(y 2) + (611/680:ℝ)*(y 3) + (3/5:ℝ)*(y 4) + (3/7:ℝ)*(y 5) + (9/28:ℝ)*(y 6) + (1/4:ℝ)*(y 7) + (1/5:ℝ)*(y 8) + (9/55:ℝ)*(y 9) + (3/22:ℝ)*(y 10) + (3/26:ℝ)*(y 11) + (9/91:ℝ)*(y 12) + (3/35:ℝ)*(y 13) + (3/40:ℝ)*(y 14) + (9/136:ℝ)*(y 15) + (1/17:ℝ)*(y 16):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 12 (by simp)
    change v 13=subsetAvg univ 13 (fun T=>F (top c T)-B)+v 12 at H
    linarith only [H,w13,v12]
  have w14:subsetAvg (univ:Finset (Fin 17)) 14 (fun T=>F (top c T)-B)=(14/17:ℝ)*(y 0) + (21/136:ℝ)*(y 1) + (7/340:ℝ)*(y 2) + (1/680:ℝ)*(y 3):=by
    rw [averaged_rank_max c sorted F B 13]
    change (∑ i:Fin 17, ((17-1-i.val).choose 13:ℝ)*y i)/(Nat.choose 17 14:ℝ)=_
    exact rank_weights_17_14 y
  have v14:v 14=(105/17:ℝ)*(y 0) + (385/136:ℝ)*(y 1) + (203/136:ℝ)*(y 2) + (9/10:ℝ)*(y 3) + (3/5:ℝ)*(y 4) + (3/7:ℝ)*(y 5) + (9/28:ℝ)*(y 6) + (1/4:ℝ)*(y 7) + (1/5:ℝ)*(y 8) + (9/55:ℝ)*(y 9) + (3/22:ℝ)*(y 10) + (3/26:ℝ)*(y 11) + (9/91:ℝ)*(y 12) + (3/35:ℝ)*(y 13) + (3/40:ℝ)*(y 14) + (9/136:ℝ)*(y 15) + (1/17:ℝ)*(y 16):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 13 (by simp)
    change v 14=subsetAvg univ 14 (fun T=>F (top c T)-B)+v 13 at H
    linarith only [H,w14,v13]
  have w15:subsetAvg (univ:Finset (Fin 17)) 15 (fun T=>F (top c T)-B)=(15/17:ℝ)*(y 0) + (15/136:ℝ)*(y 1) + (1/136:ℝ)*(y 2):=by
    rw [averaged_rank_max c sorted F B 14]
    change (∑ i:Fin 17, ((17-1-i.val).choose 14:ℝ)*y i)/(Nat.choose 17 15:ℝ)=_
    exact rank_weights_17_15 y
  have v15:v 15=(120/17:ℝ)*(y 0) + (50/17:ℝ)*(y 1) + (3/2:ℝ)*(y 2) + (9/10:ℝ)*(y 3) + (3/5:ℝ)*(y 4) + (3/7:ℝ)*(y 5) + (9/28:ℝ)*(y 6) + (1/4:ℝ)*(y 7) + (1/5:ℝ)*(y 8) + (9/55:ℝ)*(y 9) + (3/22:ℝ)*(y 10) + (3/26:ℝ)*(y 11) + (9/91:ℝ)*(y 12) + (3/35:ℝ)*(y 13) + (3/40:ℝ)*(y 14) + (9/136:ℝ)*(y 15) + (1/17:ℝ)*(y 16):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 14 (by simp)
    change v 15=subsetAvg univ 15 (fun T=>F (top c T)-B)+v 14 at H
    linarith only [H,w15,v14]
  have w16:subsetAvg (univ:Finset (Fin 17)) 16 (fun T=>F (top c T)-B)=(16/17:ℝ)*(y 0) + (1/17:ℝ)*(y 1):=by
    rw [averaged_rank_max c sorted F B 15]
    change (∑ i:Fin 17, ((17-1-i.val).choose 15:ℝ)*y i)/(Nat.choose 17 16:ℝ)=_
    exact rank_weights_17_16 y
  have v16:v 16=8*(y 0) + 3*(y 1) + (3/2:ℝ)*(y 2) + (9/10:ℝ)*(y 3) + (3/5:ℝ)*(y 4) + (3/7:ℝ)*(y 5) + (9/28:ℝ)*(y 6) + (1/4:ℝ)*(y 7) + (1/5:ℝ)*(y 8) + (9/55:ℝ)*(y 9) + (3/22:ℝ)*(y 10) + (3/26:ℝ)*(y 11) + (9/91:ℝ)*(y 12) + (3/35:ℝ)*(y 13) + (3/40:ℝ)*(y 14) + (9/136:ℝ)*(y 15) + (1/17:ℝ)*(y 16):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 15 (by simp)
    change v 16=subsetAvg univ 16 (fun T=>F (top c T)-B)+v 15 at H
    linarith only [H,w16,v15]
  have w17:subsetAvg (univ:Finset (Fin 17)) 17 (fun T=>F (top c T)-B)=(y 0):=by
    rw [averaged_rank_max c sorted F B 16]
    change (∑ i:Fin 17, ((17-1-i.val).choose 16:ℝ)*y i)/(Nat.choose 17 17:ℝ)=_
    exact rank_weights_17_17 y
  have v17:v 17=9*(y 0) + 3*(y 1) + (3/2:ℝ)*(y 2) + (9/10:ℝ)*(y 3) + (3/5:ℝ)*(y 4) + (3/7:ℝ)*(y 5) + (9/28:ℝ)*(y 6) + (1/4:ℝ)*(y 7) + (1/5:ℝ)*(y 8) + (9/55:ℝ)*(y 9) + (3/22:ℝ)*(y 10) + (3/26:ℝ)*(y 11) + (9/91:ℝ)*(y 12) + (3/35:ℝ)*(y 13) + (3/40:ℝ)*(y 14) + (9/136:ℝ)*(y 15) + (1/17:ℝ)*(y 16):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 16 (by simp)
    change v 17=subsetAvg univ 17 (fun T=>F (top c T)-B)+v 16 at H
    linarith only [H,w17,v16]
  have row3:-1*(F B) + 3*(x 0) + 2*(y 0)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 0)) (bounds 0 (mem_univ _)) muB (act 0)).2.2.2]
  have row6:-1*(y 0) + (y 1)≤0:=by
    have Q:(c 1:ℝ)≤c 0:=by exact_mod_cast sorted (by decide : (0:Fin 17)≤1)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row7:-1*(F 0) + (x 1) + (y 1)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 1))]
  have row13:-1*(y 1) + (y 2)≤0:=by
    have Q:(c 2:ℝ)≤c 1:=by exact_mod_cast sorted (by decide : (1:Fin 17)≤2)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row14:-1*(F 0) + (x 2) + (y 2)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 2))]
  have row20:-1*(y 2) + (y 3)≤0:=by
    have Q:(c 3:ℝ)≤c 2:=by exact_mod_cast sorted (by decide : (2:Fin 17)≤3)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row21:-1*(F 0) + (x 3) + (y 3)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 3))]
  have row24:-1*(F B) + 3*(x 3) + 2*(y 3)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 3)) (bounds 3 (mem_univ _)) muB (act 3)).2.2.2]
  have row27:-1*(y 3) + (y 4)≤0:=by
    have Q:(c 4:ℝ)≤c 3:=by exact_mod_cast sorted (by decide : (3:Fin 17)≤4)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row31:-1*(F B) + 3*(x 4) + 2*(y 4)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 4)) (bounds 4 (mem_univ _)) muB (act 4)).2.2.2]
  have row34:-1*(y 4) + (y 5)≤0:=by
    have Q:(c 5:ℝ)≤c 4:=by exact_mod_cast sorted (by decide : (4:Fin 17)≤5)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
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
  have row107:-1*B + 2*(x 15) + (y 15)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 15)) (bounds 15 (mem_univ _)) muB (act 15)).2.2.1]
  have row108:-1*(F B) + 3*(x 15) + 2*(y 15)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 15)) (bounds 15 (mem_univ _)) muB (act 15)).2.2.2]
  have row113:-1*B + (F 0) + (x 16)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 16:ℝ)]
  have row114:-1*B + 2*(x 16) + (y 16)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 16)) (bounds 16 (mem_univ _)) muB (act 16)).2.2.1]
  have avgX:xAvg F B c univ=(1/17:ℝ)*(x 0) + (1/17:ℝ)*(x 1) + (1/17:ℝ)*(x 2) + (1/17:ℝ)*(x 3) + (1/17:ℝ)*(x 4) + (1/17:ℝ)*(x 5) + (1/17:ℝ)*(x 6) + (1/17:ℝ)*(x 7) + (1/17:ℝ)*(x 8) + (1/17:ℝ)*(x 9) + (1/17:ℝ)*(x 10) + (1/17:ℝ)*(x 11) + (1/17:ℝ)*(x 12) + (1/17:ℝ)*(x 13) + (1/17:ℝ)*(x 14) + (1/17:ℝ)*(x 15) + (1/17:ℝ)*(x 16):=by
    unfold xAvg average
    simp only [card_univ,Fintype.card_fin]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 17)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (1:Fin 17)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (2:Fin 17)∉({3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (3:Fin 17)∉({4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (4:Fin 17)∉({5,6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (5:Fin 17)∉({6,7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (6:Fin 17)∉({7,8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (7:Fin 17)∉({8,9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (8:Fin 17)∉({9,10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (9:Fin 17)∉({10,11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (10:Fin 17)∉({11,12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (11:Fin 17)∉({12,13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (12:Fin 17)∉({13,14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (13:Fin 17)∉({14,15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (14:Fin 17)∉({15,16}:Finset (Fin 17))),Finset.sum_insert (by decide : (15:Fin 17)∉({16}:Finset (Fin 17))),Finset.sum_singleton]
    norm_num [x] <;> ring
  have row118:(-1/17:ℝ)*(y 0) + (-1/17:ℝ)*(y 1) + (-1/17:ℝ)*(y 2) + (-1/17:ℝ)*(y 3) + (-1/17:ℝ)*(y 4) + (-1/17:ℝ)*(y 5) + (-1/17:ℝ)*(y 6) + (-1/17:ℝ)*(y 7) + (-1/17:ℝ)*(y 8) + (-1/17:ℝ)*(y 9) + (-1/17:ℝ)*(y 10) + (-1/17:ℝ)*(y 11) + (-1/17:ℝ)*(y 12) + (-1/17:ℝ)*(y 13) + (-1/17:ℝ)*(y 14) + (-1/17:ℝ)*(y 15) + (-1/17:ℝ)*(y 16) + (g 1)≤0:=by
    have A:=averaged_G_le_V M 1
    change g 1≤v 1 at A
    rw [v1] at A
    linarith only [A]
  have row120:(-3/17:ℝ)*(y 0) + (-23/136:ℝ)*(y 1) + (-11/68:ℝ)*(y 2) + (-21/136:ℝ)*(y 3) + (-5/34:ℝ)*(y 4) + (-19/136:ℝ)*(y 5) + (-9/68:ℝ)*(y 6) + (-1/8:ℝ)*(y 7) + (-2/17:ℝ)*(y 8) + (-15/136:ℝ)*(y 9) + (-7/68:ℝ)*(y 10) + (-13/136:ℝ)*(y 11) + (-3/34:ℝ)*(y 12) + (-11/136:ℝ)*(y 13) + (-5/68:ℝ)*(y 14) + (-9/136:ℝ)*(y 15) + (-1/17:ℝ)*(y 16) + (g 2)≤0:=by
    have A:=averaged_G_le_V M 2
    change g 2≤v 2 at A
    rw [v2] at A
    linarith only [A]
  have row122:(-6/17:ℝ)*(y 0) + (-11/34:ℝ)*(y 1) + (-201/680:ℝ)*(y 2) + (-183/680:ℝ)*(y 3) + (-83/340:ℝ)*(y 4) + (-15/68:ℝ)*(y 5) + (-27/136:ℝ)*(y 6) + (-121/680:ℝ)*(y 7) + (-27/170:ℝ)*(y 8) + (-12/85:ℝ)*(y 9) + (-1/8:ℝ)*(y 10) + (-15/136:ℝ)*(y 11) + (-33/340:ℝ)*(y 12) + (-29/340:ℝ)*(y 13) + (-3/40:ℝ)*(y 14) + (-9/136:ℝ)*(y 15) + (-1/17:ℝ)*(y 16) + (g 3)≤0:=by
    have A:=averaged_G_le_V M 3
    change g 3≤v 3 at A
    rw [v3] at A
    linarith only [A]
  have row124:(-10/17:ℝ)*(y 0) + (-35/68:ℝ)*(y 1) + (-61/136:ℝ)*(y 2) + (-109/280:ℝ)*(y 3) + (-801/2380:ℝ)*(y 4) + (-69/238:ℝ)*(y 5) + (-237/952:ℝ)*(y 6) + (-29/136:ℝ)*(y 7) + (-31/170:ℝ)*(y 8) + (-53/340:ℝ)*(y 9) + (-127/952:ℝ)*(y 10) + (-109/952:ℝ)*(y 11) + (-47/476:ℝ)*(y 12) + (-3/35:ℝ)*(y 13) + (-3/40:ℝ)*(y 14) + (-9/136:ℝ)*(y 15) + (-1/17:ℝ)*(y 16) + (g 4)≤0:=by
    have A:=averaged_G_le_V M 4
    change g 4≤v 4 at A
    rw [v4] at A
    linarith only [A]
  have row125:(-1/17:ℝ)*(x 0) + (-1/17:ℝ)*(x 1) + (-1/17:ℝ)*(x 2) + (-1/17:ℝ)*(x 3) + (-1/17:ℝ)*(x 4) + (-1/17:ℝ)*(x 5) + (-1/17:ℝ)*(x 6) + (-1/17:ℝ)*(x 7) + (-1/17:ℝ)*(x 8) + (-1/17:ℝ)*(x 9) + (-1/17:ℝ)*(x 10) + (-1/17:ℝ)*(x 11) + (-1/17:ℝ)*(x 12) + (-1/17:ℝ)*(x 13) + (-1/17:ℝ)*(x 14) + (-1/17:ℝ)*(x 15) + (-1/17:ℝ)*(x 16) + (g 5)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 5 (by decide) (by simp)
    change g 5≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row126:(-15/17:ℝ)*(y 0) + (-25/34:ℝ)*(y 1) + (-83/136:ℝ)*(y 2) + (-2403/4760:ℝ)*(y 3) + (-3222/7735:ℝ)*(y 4) + (-531/1547:ℝ)*(y 5) + (-3501/12376:ℝ)*(y 6) + (-413/1768:ℝ)*(y 7) + (-214/1105:ℝ)*(y 8) + (-21/130:ℝ)*(y 9) + (-1681/12376:ℝ)*(y 10) + (-1427/12376:ℝ)*(y 11) + (-9/91:ℝ)*(y 12) + (-3/35:ℝ)*(y 13) + (-3/40:ℝ)*(y 14) + (-9/136:ℝ)*(y 15) + (-1/17:ℝ)*(y 16) + (g 5)≤0:=by
    have A:=averaged_G_le_V M 5
    change g 5≤v 5 at A
    rw [v5] at A
    linarith only [A]
  have row127:(-1/17:ℝ)*(x 0) + (-1/17:ℝ)*(x 1) + (-1/17:ℝ)*(x 2) + (-1/17:ℝ)*(x 3) + (-1/17:ℝ)*(x 4) + (-1/17:ℝ)*(x 5) + (-1/17:ℝ)*(x 6) + (-1/17:ℝ)*(x 7) + (-1/17:ℝ)*(x 8) + (-1/17:ℝ)*(x 9) + (-1/17:ℝ)*(x 10) + (-1/17:ℝ)*(x 11) + (-1/17:ℝ)*(x 12) + (-1/17:ℝ)*(x 13) + (-1/17:ℝ)*(x 14) + (-1/17:ℝ)*(x 15) + (-1/17:ℝ)*(x 16) + (g 6)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 6 (by decide) (by simp)
    change g 6≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row129:(-1/17:ℝ)*(x 0) + (-1/17:ℝ)*(x 1) + (-1/17:ℝ)*(x 2) + (-1/17:ℝ)*(x 3) + (-1/17:ℝ)*(x 4) + (-1/17:ℝ)*(x 5) + (-1/17:ℝ)*(x 6) + (-1/17:ℝ)*(x 7) + (-1/17:ℝ)*(x 8) + (-1/17:ℝ)*(x 9) + (-1/17:ℝ)*(x 10) + (-1/17:ℝ)*(x 11) + (-1/17:ℝ)*(x 12) + (-1/17:ℝ)*(x 13) + (-1/17:ℝ)*(x 14) + (-1/17:ℝ)*(x 15) + (-1/17:ℝ)*(x 16) + (g 7)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 7 (by decide) (by simp)
    change g 7≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row131:(-1/17:ℝ)*(x 0) + (-1/17:ℝ)*(x 1) + (-1/17:ℝ)*(x 2) + (-1/17:ℝ)*(x 3) + (-1/17:ℝ)*(x 4) + (-1/17:ℝ)*(x 5) + (-1/17:ℝ)*(x 6) + (-1/17:ℝ)*(x 7) + (-1/17:ℝ)*(x 8) + (-1/17:ℝ)*(x 9) + (-1/17:ℝ)*(x 10) + (-1/17:ℝ)*(x 11) + (-1/17:ℝ)*(x 12) + (-1/17:ℝ)*(x 13) + (-1/17:ℝ)*(x 14) + (-1/17:ℝ)*(x 15) + (-1/17:ℝ)*(x 16) + (g 8)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 8 (by decide) (by simp)
    change g 8≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row133:(-1/17:ℝ)*(x 0) + (-1/17:ℝ)*(x 1) + (-1/17:ℝ)*(x 2) + (-1/17:ℝ)*(x 3) + (-1/17:ℝ)*(x 4) + (-1/17:ℝ)*(x 5) + (-1/17:ℝ)*(x 6) + (-1/17:ℝ)*(x 7) + (-1/17:ℝ)*(x 8) + (-1/17:ℝ)*(x 9) + (-1/17:ℝ)*(x 10) + (-1/17:ℝ)*(x 11) + (-1/17:ℝ)*(x 12) + (-1/17:ℝ)*(x 13) + (-1/17:ℝ)*(x 14) + (-1/17:ℝ)*(x 15) + (-1/17:ℝ)*(x 16) + (g 9)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 9 (by decide) (by simp)
    change g 9≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row135:(-1/17:ℝ)*(x 0) + (-1/17:ℝ)*(x 1) + (-1/17:ℝ)*(x 2) + (-1/17:ℝ)*(x 3) + (-1/17:ℝ)*(x 4) + (-1/17:ℝ)*(x 5) + (-1/17:ℝ)*(x 6) + (-1/17:ℝ)*(x 7) + (-1/17:ℝ)*(x 8) + (-1/17:ℝ)*(x 9) + (-1/17:ℝ)*(x 10) + (-1/17:ℝ)*(x 11) + (-1/17:ℝ)*(x 12) + (-1/17:ℝ)*(x 13) + (-1/17:ℝ)*(x 14) + (-1/17:ℝ)*(x 15) + (-1/17:ℝ)*(x 16) + (g 10)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 10 (by decide) (by simp)
    change g 10≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row137:(-1/17:ℝ)*(x 0) + (-1/17:ℝ)*(x 1) + (-1/17:ℝ)*(x 2) + (-1/17:ℝ)*(x 3) + (-1/17:ℝ)*(x 4) + (-1/17:ℝ)*(x 5) + (-1/17:ℝ)*(x 6) + (-1/17:ℝ)*(x 7) + (-1/17:ℝ)*(x 8) + (-1/17:ℝ)*(x 9) + (-1/17:ℝ)*(x 10) + (-1/17:ℝ)*(x 11) + (-1/17:ℝ)*(x 12) + (-1/17:ℝ)*(x 13) + (-1/17:ℝ)*(x 14) + (-1/17:ℝ)*(x 15) + (-1/17:ℝ)*(x 16) + (g 11)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 11 (by decide) (by simp)
    change g 11≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row139:(-1/17:ℝ)*(x 0) + (-1/17:ℝ)*(x 1) + (-1/17:ℝ)*(x 2) + (-1/17:ℝ)*(x 3) + (-1/17:ℝ)*(x 4) + (-1/17:ℝ)*(x 5) + (-1/17:ℝ)*(x 6) + (-1/17:ℝ)*(x 7) + (-1/17:ℝ)*(x 8) + (-1/17:ℝ)*(x 9) + (-1/17:ℝ)*(x 10) + (-1/17:ℝ)*(x 11) + (-1/17:ℝ)*(x 12) + (-1/17:ℝ)*(x 13) + (-1/17:ℝ)*(x 14) + (-1/17:ℝ)*(x 15) + (-1/17:ℝ)*(x 16) + (g 12)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 12 (by decide) (by simp)
    change g 12≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row141:(-1/17:ℝ)*(x 0) + (-1/17:ℝ)*(x 1) + (-1/17:ℝ)*(x 2) + (-1/17:ℝ)*(x 3) + (-1/17:ℝ)*(x 4) + (-1/17:ℝ)*(x 5) + (-1/17:ℝ)*(x 6) + (-1/17:ℝ)*(x 7) + (-1/17:ℝ)*(x 8) + (-1/17:ℝ)*(x 9) + (-1/17:ℝ)*(x 10) + (-1/17:ℝ)*(x 11) + (-1/17:ℝ)*(x 12) + (-1/17:ℝ)*(x 13) + (-1/17:ℝ)*(x 14) + (-1/17:ℝ)*(x 15) + (-1/17:ℝ)*(x 16) + (g 13)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 13 (by decide) (by simp)
    change g 13≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row143:(-1/17:ℝ)*(x 0) + (-1/17:ℝ)*(x 1) + (-1/17:ℝ)*(x 2) + (-1/17:ℝ)*(x 3) + (-1/17:ℝ)*(x 4) + (-1/17:ℝ)*(x 5) + (-1/17:ℝ)*(x 6) + (-1/17:ℝ)*(x 7) + (-1/17:ℝ)*(x 8) + (-1/17:ℝ)*(x 9) + (-1/17:ℝ)*(x 10) + (-1/17:ℝ)*(x 11) + (-1/17:ℝ)*(x 12) + (-1/17:ℝ)*(x 13) + (-1/17:ℝ)*(x 14) + (-1/17:ℝ)*(x 15) + (-1/17:ℝ)*(x 16) + (g 14)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 14 (by decide) (by simp)
    change g 14≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row145:(-1/17:ℝ)*(x 0) + (-1/17:ℝ)*(x 1) + (-1/17:ℝ)*(x 2) + (-1/17:ℝ)*(x 3) + (-1/17:ℝ)*(x 4) + (-1/17:ℝ)*(x 5) + (-1/17:ℝ)*(x 6) + (-1/17:ℝ)*(x 7) + (-1/17:ℝ)*(x 8) + (-1/17:ℝ)*(x 9) + (-1/17:ℝ)*(x 10) + (-1/17:ℝ)*(x 11) + (-1/17:ℝ)*(x 12) + (-1/17:ℝ)*(x 13) + (-1/17:ℝ)*(x 14) + (-1/17:ℝ)*(x 15) + (-1/17:ℝ)*(x 16) + (g 15)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 15 (by decide) (by simp)
    change g 15≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row147:(-1/17:ℝ)*(x 0) + (-1/17:ℝ)*(x 1) + (-1/17:ℝ)*(x 2) + (-1/17:ℝ)*(x 3) + (-1/17:ℝ)*(x 4) + (-1/17:ℝ)*(x 5) + (-1/17:ℝ)*(x 6) + (-1/17:ℝ)*(x 7) + (-1/17:ℝ)*(x 8) + (-1/17:ℝ)*(x 9) + (-1/17:ℝ)*(x 10) + (-1/17:ℝ)*(x 11) + (-1/17:ℝ)*(x 12) + (-1/17:ℝ)*(x 13) + (-1/17:ℝ)*(x 14) + (-1/17:ℝ)*(x 15) + (-1/17:ℝ)*(x 16) + (g 16)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 16 (by decide) (by simp)
    change g 16≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row149:(-1/17:ℝ)*(x 0) + (-1/17:ℝ)*(x 1) + (-1/17:ℝ)*(x 2) + (-1/17:ℝ)*(x 3) + (-1/17:ℝ)*(x 4) + (-1/17:ℝ)*(x 5) + (-1/17:ℝ)*(x 6) + (-1/17:ℝ)*(x 7) + (-1/17:ℝ)*(x 8) + (-1/17:ℝ)*(x 9) + (-1/17:ℝ)*(x 10) + (-1/17:ℝ)*(x 11) + (-1/17:ℝ)*(x 12) + (-1/17:ℝ)*(x 13) + (-1/17:ℝ)*(x 14) + (-1/17:ℝ)*(x 15) + (-1/17:ℝ)*(x 16) + (g 17)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 17 (by decide) (by simp)
    change g 17≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have cert:=avg_active_17_dual B (F B) (F 0) x y g row3 row6 row7 row13 row14 row20 row21 row24 row27 row31 row34 row38 row42 row45 row49 row52 row57 row59 row64 row66 row71 row73 row78 row80 row85 row87 row92 row94 row99 row101 row106 row107 row108 row113 row114 row118 row120 row122 row124 row125 row126 row127 row129 row131 row133 row135 row137 row139 row141 row143 row145 row147 row149
  have E:=averaged_E_sum M muB 17 (by simp)
  have D:=averaged_D_sum M hF muB bounds 17 (by simp)
  have eFull:subsetAvg (univ:Finset (Fin 17)) 17 (subsetE M)=subsetE M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 17)) (subsetE M)
  have dFull:subsetAvg (univ:Finset (Fin 17)) 17 (subsetD M)=subsetD M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 17)) (subsetD M)
  rw [eFull] at E
  rw [dFull] at D
  change subsetE M univ=∑ j∈range 17,v (j+1) at E
  change subsetD M univ=∑ j∈range 17,g (j+1) at D
  simp only [sum_range_succ,sum_range_zero,zero_add] at E D
  rw [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17] at E
  unfold subsetE base at E
  unfold subsetD at D
  norm_num at E D
  linarith only [E,D,cert]

#print axioms avg_active_17_dual
#print axioms average_exact_active_17_sorted
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

theorem active_17_exact_bound (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)(card:S.card=17)
    (active:∀ i∈S,B≤F (c i)):
    1622*M.RB S≤1647*M.HB S:=by
  obtain ⟨v,hv,sort⟩:=descending_enumeration c 17 S card
  have vu:(univ:Finset (Fin 17)).map v⊆U:=by rw [hv]; exact hs
  let Q:=restrictRecurrences M v vu
  have vb:∀ i∈(univ:Finset (Fin 17)),((c∘v) i:ℝ)≤B:=by
    intro i hi
    apply bounds (v i);apply hs
    rw [←hv];exact mem_map.mpr ⟨i,hi,rfl⟩
  have va:∀ i:Fin 17, B≤F ((c∘v) i):=by
    intro i;apply active (v i);rw [←hv];exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have H:=average_exact_active_17_sorted Q hF muB vb va sort
  change 1622*M.RB (univ.map v)≤1647*M.HB (univ.map v) at H
  rwa [hv] at H

theorem active_17_pruned_bound (M:Recurrences F c B U)(hF:StageShape F)
    (B0:0≤B)(bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)
    (card:(activeSet F B c S).card=17):
    1622*M.RB S≤1647*M.HB S:=by
  rcases le_or_gt B (F 0) with h|h
  · have E:=high_mean_full_eq M hF h bounds S hs
    have H:=B0.trans (hb_ge M hF S hs)
    linarith only [E,H]
  · have R:=rb_eq_prune M hF S hs
    have H:=hb_ge_prune M hF bounds S hs
    have A:=active_17_exact_bound M hF h.le bounds (activeSet F B c S) ((active_subset S).trans hs) card
      (fun i hi=>(active_mem S i).mp hi |>.2)
    linarith only [R,H,A]

theorem actual_integrable_17_active {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x→(c i:ℝ)≤(c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let G:=oneRandomStages F c x
    (activeSet F B c U).card=17 → 1622*revealedOrder G≤1647*hiddenOrder G:=by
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
  have H:=active_17_pruned_bound Q shape (NNReal.coe_nonneg _) ub U Subset.rfl card
  change 1622*revTest G id (insert b (insert x U))≤1647*hidSet G (insert b (insert x U)) at H
  have E:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by
    ext i; simp [U];tauto
  rw [E] at H
  change 1622*revealedOrder G≤1647*hiddenOrder G
  simpa [revTest,hidSet,revealedOrder,hiddenOrder] using H

#print axioms active_17_exact_bound
#print axioms active_17_pruned_bound
#print axioms actual_integrable_17_active


end
end HeterogeneousSure
end OrderValue
