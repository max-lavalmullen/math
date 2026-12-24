import MathProofs.OrderValueActiveCounts.AverageActiveRecurrences
import MathProofs.OrderValueActiveCounts.SortedRecurrences
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0

/-- Rational finite-dimensional dual; abstract variables avoid
unfolding the stopping recurrences in the algebraic proof. -/
theorem avg_active_12_dual (B C μ:ℝ)(x y:Fin 12→ℝ)(g:ℕ→ℝ)
    (row3:-1*C + 3*(x 0) + 2*(y 0)≤0)
    (row6:-1*(y 0) + (y 1)≤0)
    (row7:-1*μ + (x 1) + (y 1)≤0)
    (row8:-1*B + μ + (x 1)≤0)
    (row10:-1*C + 3*(x 1) + 2*(y 1)≤0)
    (row14:-1*μ + (x 2) + (y 2)≤0)
    (row20:-1*(y 2) + (y 3)≤0)
    (row21:-1*μ + (x 3) + (y 3)≤0)
    (row23:-1*B + 2*(x 3) + (y 3)≤0)
    (row26:(x 3) + -1*(x 4)≤0)
    (row31:-1*C + 3*(x 4) + 2*(y 4)≤0)
    (row35:-1*μ + (x 5) + (y 5)≤0)
    (row38:-1*C + 3*(x 5) + 2*(y 5)≤0)
    (row43:-1*B + μ + (x 6)≤0)
    (row45:-1*C + 3*(x 6) + 2*(y 6)≤0)
    (row50:-1*B + μ + (x 7)≤0)
    (row52:-1*C + 3*(x 7) + 2*(y 7)≤0)
    (row57:-1*B + μ + (x 8)≤0)
    (row59:-1*C + 3*(x 8) + 2*(y 8)≤0)
    (row64:-1*B + μ + (x 9)≤0)
    (row66:-1*C + 3*(x 9) + 2*(y 9)≤0)
    (row70:-1*μ + (x 10) + (y 10)≤0)
    (row71:-1*B + μ + (x 10)≤0)
    (row78:-1*B + μ + (x 11)≤0)
    (row80:-1*C + 3*(x 11) + 2*(y 11)≤0)
    (row83:(-1/12:ℝ)*(y 0) + (-1/12:ℝ)*(y 1) + (-1/12:ℝ)*(y 2) + (-1/12:ℝ)*(y 3) + (-1/12:ℝ)*(y 4) + (-1/12:ℝ)*(y 5) + (-1/12:ℝ)*(y 6) + (-1/12:ℝ)*(y 7) + (-1/12:ℝ)*(y 8) + (-1/12:ℝ)*(y 9) + (-1/12:ℝ)*(y 10) + (-1/12:ℝ)*(y 11) + (g 1)≤0)
    (row85:(-1/4:ℝ)*(y 0) + (-31/132:ℝ)*(y 1) + (-29/132:ℝ)*(y 2) + (-9/44:ℝ)*(y 3) + (-25/132:ℝ)*(y 4) + (-23/132:ℝ)*(y 5) + (-7/44:ℝ)*(y 6) + (-19/132:ℝ)*(y 7) + (-17/132:ℝ)*(y 8) + (-5/44:ℝ)*(y 9) + (-13/132:ℝ)*(y 10) + (-1/12:ℝ)*(y 11) + (g 2)≤0)
    (row87:(-1/2:ℝ)*(y 0) + (-29/66:ℝ)*(y 1) + (-23/60:ℝ)*(y 2) + (-73/220:ℝ)*(y 3) + (-47/165:ℝ)*(y 4) + (-8/33:ℝ)*(y 5) + (-9/44:ℝ)*(y 6) + (-113/660:ℝ)*(y 7) + (-47/330:ℝ)*(y 8) + (-13/110:ℝ)*(y 9) + (-13/132:ℝ)*(y 10) + (-1/12:ℝ)*(y 11) + (g 3)≤0)
    (row88:(-1/12:ℝ)*(x 0) + (-1/12:ℝ)*(x 1) + (-1/12:ℝ)*(x 2) + (-1/12:ℝ)*(x 3) + (-1/12:ℝ)*(x 4) + (-1/12:ℝ)*(x 5) + (-1/12:ℝ)*(x 6) + (-1/12:ℝ)*(x 7) + (-1/12:ℝ)*(x 8) + (-1/12:ℝ)*(x 9) + (-1/12:ℝ)*(x 10) + (-1/12:ℝ)*(x 11) + (g 4)≤0)
    (row89:(-5/6:ℝ)*(y 0) + (-15/22:ℝ)*(y 1) + (-73/132:ℝ)*(y 2) + (-881/1980:ℝ)*(y 3) + (-16/45:ℝ)*(y 4) + (-28/99:ℝ)*(y 5) + (-89/396:ℝ)*(y 6) + (-71/396:ℝ)*(y 7) + (-13/90:ℝ)*(y 8) + (-13/110:ℝ)*(y 9) + (-13/132:ℝ)*(y 10) + (-1/12:ℝ)*(y 11) + (g 4)≤0)
    (row90:(-1/12:ℝ)*(x 0) + (-1/12:ℝ)*(x 1) + (-1/12:ℝ)*(x 2) + (-1/12:ℝ)*(x 3) + (-1/12:ℝ)*(x 4) + (-1/12:ℝ)*(x 5) + (-1/12:ℝ)*(x 6) + (-1/12:ℝ)*(x 7) + (-1/12:ℝ)*(x 8) + (-1/12:ℝ)*(x 9) + (-1/12:ℝ)*(x 10) + (-1/12:ℝ)*(x 11) + (g 5)≤0)
    (row92:(-1/12:ℝ)*(x 0) + (-1/12:ℝ)*(x 1) + (-1/12:ℝ)*(x 2) + (-1/12:ℝ)*(x 3) + (-1/12:ℝ)*(x 4) + (-1/12:ℝ)*(x 5) + (-1/12:ℝ)*(x 6) + (-1/12:ℝ)*(x 7) + (-1/12:ℝ)*(x 8) + (-1/12:ℝ)*(x 9) + (-1/12:ℝ)*(x 10) + (-1/12:ℝ)*(x 11) + (g 6)≤0)
    (row94:(-1/12:ℝ)*(x 0) + (-1/12:ℝ)*(x 1) + (-1/12:ℝ)*(x 2) + (-1/12:ℝ)*(x 3) + (-1/12:ℝ)*(x 4) + (-1/12:ℝ)*(x 5) + (-1/12:ℝ)*(x 6) + (-1/12:ℝ)*(x 7) + (-1/12:ℝ)*(x 8) + (-1/12:ℝ)*(x 9) + (-1/12:ℝ)*(x 10) + (-1/12:ℝ)*(x 11) + (g 7)≤0)
    (row96:(-1/12:ℝ)*(x 0) + (-1/12:ℝ)*(x 1) + (-1/12:ℝ)*(x 2) + (-1/12:ℝ)*(x 3) + (-1/12:ℝ)*(x 4) + (-1/12:ℝ)*(x 5) + (-1/12:ℝ)*(x 6) + (-1/12:ℝ)*(x 7) + (-1/12:ℝ)*(x 8) + (-1/12:ℝ)*(x 9) + (-1/12:ℝ)*(x 10) + (-1/12:ℝ)*(x 11) + (g 8)≤0)
    (row98:(-1/12:ℝ)*(x 0) + (-1/12:ℝ)*(x 1) + (-1/12:ℝ)*(x 2) + (-1/12:ℝ)*(x 3) + (-1/12:ℝ)*(x 4) + (-1/12:ℝ)*(x 5) + (-1/12:ℝ)*(x 6) + (-1/12:ℝ)*(x 7) + (-1/12:ℝ)*(x 8) + (-1/12:ℝ)*(x 9) + (-1/12:ℝ)*(x 10) + (-1/12:ℝ)*(x 11) + (g 9)≤0)
    (row100:(-1/12:ℝ)*(x 0) + (-1/12:ℝ)*(x 1) + (-1/12:ℝ)*(x 2) + (-1/12:ℝ)*(x 3) + (-1/12:ℝ)*(x 4) + (-1/12:ℝ)*(x 5) + (-1/12:ℝ)*(x 6) + (-1/12:ℝ)*(x 7) + (-1/12:ℝ)*(x 8) + (-1/12:ℝ)*(x 9) + (-1/12:ℝ)*(x 10) + (-1/12:ℝ)*(x 11) + (g 10)≤0)
    (row102:(-1/12:ℝ)*(x 0) + (-1/12:ℝ)*(x 1) + (-1/12:ℝ)*(x 2) + (-1/12:ℝ)*(x 3) + (-1/12:ℝ)*(x 4) + (-1/12:ℝ)*(x 5) + (-1/12:ℝ)*(x 6) + (-1/12:ℝ)*(x 7) + (-1/12:ℝ)*(x 8) + (-1/12:ℝ)*(x 9) + (-1/12:ℝ)*(x 10) + (-1/12:ℝ)*(x 11) + (g 11)≤0)
    (row104:(-1/12:ℝ)*(x 0) + (-1/12:ℝ)*(x 1) + (-1/12:ℝ)*(x 2) + (-1/12:ℝ)*(x 3) + (-1/12:ℝ)*(x 4) + (-1/12:ℝ)*(x 5) + (-1/12:ℝ)*(x 6) + (-1/12:ℝ)*(x 7) + (-1/12:ℝ)*(x 8) + (-1/12:ℝ)*(x 9) + (-1/12:ℝ)*(x 10) + (-1/12:ℝ)*(x 11) + (g 12)≤0)
    : (-21/2171:ℝ)*B + (-21/2171:ℝ)*C + (-7/2171:ℝ)*(y 0) + (-7/4342:ℝ)*(y 1) + (-21/21710:ℝ)*(y 2) + (-7/10855:ℝ)*(y 3) + (-1/2171:ℝ)*(y 4) + (-3/8684:ℝ)*(y 5) + (-7/26052:ℝ)*(y 6) + (-7/32565:ℝ)*(y 7) + (-21/119405:ℝ)*(y 8) + (-7/47762:ℝ)*(y 9) + (-7/56446:ℝ)*(y 10) + (-3/28223:ℝ)*(y 11) + (1/182:ℝ)*(g 1) + (1/182:ℝ)*(g 2) + (1/182:ℝ)*(g 3) + (1/182:ℝ)*(g 4) + (1/182:ℝ)*(g 5) + (1/182:ℝ)*(g 6) + (1/182:ℝ)*(g 7) + (1/182:ℝ)*(g 8) + (1/182:ℝ)*(g 9) + (1/182:ℝ)*(g 10) + (1/182:ℝ)*(g 11) + (1/182:ℝ)*(g 12)≤0:=by
    linear_combination (35/26052:ℝ)*row3 + (1/2338:ℝ)*row6 + (37463/26078052:ℝ)*row7 + (2962/6519513:ℝ)*row8 + (9299/13039026:ℝ)*row10 + (35/8684:ℝ)*row14 + (23/36740:ℝ)*row20 + (277/167167:ℝ)*row21 + (321/334334:ℝ)*row23 + (303/668668:ℝ)*row26 + (1499/1003002:ℝ)*row31 + (1/15197:ℝ)*row35 + (241/182364:ℝ)*row38 + (513/1337336:ℝ)*row43 + (4877/4012008:ℝ)*row45 + (5193/6686680:ℝ)*row50 + (21757/20060040:ℝ)*row52 + (543/477620:ℝ)*row57 + (691/716430:ℝ)*row59 + (279/191048:ℝ)*row64 + (491/573144:ℝ)*row66 + (2837/1862718:ℝ)*row70 + (9341/3725436:ℝ)*row71 + (3151/1580488:ℝ)*row78 + (1073/1580488:ℝ)*row80 + (1/182:ℝ)*row83 + (1/182:ℝ)*row85 + (1/182:ℝ)*row87 + (67/15197:ℝ)*row88 + (33/30394:ℝ)*row89 + (1/182:ℝ)*row90 + (1/182:ℝ)*row92 + (1/182:ℝ)*row94 + (1/182:ℝ)*row96 + (1/182:ℝ)*row98 + (1/182:ℝ)*row100 + (1/182:ℝ)*row102 + (1/182:ℝ)*row104

/-- Same sharp bound from subset-cardinality averages. -/
theorem average_exact_active_12_sorted {F:ℝ→ℝ}{c:Fin 12→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 12)),(c i:ℝ)≤B)
    (act:∀ i:Fin 12, B≤F (c i))(sorted:Antitone c):
    2129*M.RB univ≤2171*M.HB univ:=by
  let x:Fin 12→ℝ:=fun i=>deficit F B (c i)
  let y:Fin 12→ℝ:=fun i=>surplus F B (c i)
  let g:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetG M)
  let v:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetV M)
  have v0:v 0=0:=by
    simp [v,subsetAvg_zero,subsetV_empty M muB]
  have enum:(univ:Finset (Fin 12))=({0,1,2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12)):=by decide
  have w1:subsetAvg (univ:Finset (Fin 12)) 1 (fun T=>F (top c T)-B)=(1/12:ℝ)*(y 0) + (1/12:ℝ)*(y 1) + (1/12:ℝ)*(y 2) + (1/12:ℝ)*(y 3) + (1/12:ℝ)*(y 4) + (1/12:ℝ)*(y 5) + (1/12:ℝ)*(y 6) + (1/12:ℝ)*(y 7) + (1/12:ℝ)*(y 8) + (1/12:ℝ)*(y 9) + (1/12:ℝ)*(y 10) + (1/12:ℝ)*(y 11):=by
    rw [averaged_rank_max c sorted F B 0]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 12)∉({1,2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (1:Fin 12)∉({2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (2:Fin 12)∉({3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (3:Fin 12)∉({4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (4:Fin 12)∉({5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (5:Fin 12)∉({6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (6:Fin 12)∉({7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (7:Fin 12)∉({8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (8:Fin 12)∉({9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (9:Fin 12)∉({10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (10:Fin 12)∉({11}:Finset (Fin 12))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v1:v 1=(1/12:ℝ)*(y 0) + (1/12:ℝ)*(y 1) + (1/12:ℝ)*(y 2) + (1/12:ℝ)*(y 3) + (1/12:ℝ)*(y 4) + (1/12:ℝ)*(y 5) + (1/12:ℝ)*(y 6) + (1/12:ℝ)*(y 7) + (1/12:ℝ)*(y 8) + (1/12:ℝ)*(y 9) + (1/12:ℝ)*(y 10) + (1/12:ℝ)*(y 11):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 0 (by simp)
    change v 1=subsetAvg univ 1 (fun T=>F (top c T)-B)+v 0 at H
    linarith only [H,w1,v0]
  have w2:subsetAvg (univ:Finset (Fin 12)) 2 (fun T=>F (top c T)-B)=(1/6:ℝ)*(y 0) + (5/33:ℝ)*(y 1) + (3/22:ℝ)*(y 2) + (4/33:ℝ)*(y 3) + (7/66:ℝ)*(y 4) + (1/11:ℝ)*(y 5) + (5/66:ℝ)*(y 6) + (2/33:ℝ)*(y 7) + (1/22:ℝ)*(y 8) + (1/33:ℝ)*(y 9) + (1/66:ℝ)*(y 10):=by
    rw [averaged_rank_max c sorted F B 1]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 12)∉({1,2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (1:Fin 12)∉({2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (2:Fin 12)∉({3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (3:Fin 12)∉({4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (4:Fin 12)∉({5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (5:Fin 12)∉({6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (6:Fin 12)∉({7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (7:Fin 12)∉({8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (8:Fin 12)∉({9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (9:Fin 12)∉({10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (10:Fin 12)∉({11}:Finset (Fin 12))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v2:v 2=(1/4:ℝ)*(y 0) + (31/132:ℝ)*(y 1) + (29/132:ℝ)*(y 2) + (9/44:ℝ)*(y 3) + (25/132:ℝ)*(y 4) + (23/132:ℝ)*(y 5) + (7/44:ℝ)*(y 6) + (19/132:ℝ)*(y 7) + (17/132:ℝ)*(y 8) + (5/44:ℝ)*(y 9) + (13/132:ℝ)*(y 10) + (1/12:ℝ)*(y 11):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 1 (by simp)
    change v 2=subsetAvg univ 2 (fun T=>F (top c T)-B)+v 1 at H
    linarith only [H,w2,v1]
  have w3:subsetAvg (univ:Finset (Fin 12)) 3 (fun T=>F (top c T)-B)=(1/4:ℝ)*(y 0) + (9/44:ℝ)*(y 1) + (9/55:ℝ)*(y 2) + (7/55:ℝ)*(y 3) + (21/220:ℝ)*(y 4) + (3/44:ℝ)*(y 5) + (1/22:ℝ)*(y 6) + (3/110:ℝ)*(y 7) + (3/220:ℝ)*(y 8) + (1/220:ℝ)*(y 9):=by
    rw [averaged_rank_max c sorted F B 2]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 12)∉({1,2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (1:Fin 12)∉({2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (2:Fin 12)∉({3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (3:Fin 12)∉({4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (4:Fin 12)∉({5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (5:Fin 12)∉({6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (6:Fin 12)∉({7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (7:Fin 12)∉({8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (8:Fin 12)∉({9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (9:Fin 12)∉({10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (10:Fin 12)∉({11}:Finset (Fin 12))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v3:v 3=(1/2:ℝ)*(y 0) + (29/66:ℝ)*(y 1) + (23/60:ℝ)*(y 2) + (73/220:ℝ)*(y 3) + (47/165:ℝ)*(y 4) + (8/33:ℝ)*(y 5) + (9/44:ℝ)*(y 6) + (113/660:ℝ)*(y 7) + (47/330:ℝ)*(y 8) + (13/110:ℝ)*(y 9) + (13/132:ℝ)*(y 10) + (1/12:ℝ)*(y 11):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 2 (by simp)
    change v 3=subsetAvg univ 3 (fun T=>F (top c T)-B)+v 2 at H
    linarith only [H,w3,v2]
  have w4:subsetAvg (univ:Finset (Fin 12)) 4 (fun T=>F (top c T)-B)=(1/3:ℝ)*(y 0) + (8/33:ℝ)*(y 1) + (28/165:ℝ)*(y 2) + (56/495:ℝ)*(y 3) + (7/99:ℝ)*(y 4) + (4/99:ℝ)*(y 5) + (2/99:ℝ)*(y 6) + (4/495:ℝ)*(y 7) + (1/495:ℝ)*(y 8):=by
    rw [averaged_rank_max c sorted F B 3]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 12)∉({1,2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (1:Fin 12)∉({2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (2:Fin 12)∉({3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (3:Fin 12)∉({4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (4:Fin 12)∉({5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (5:Fin 12)∉({6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (6:Fin 12)∉({7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (7:Fin 12)∉({8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (8:Fin 12)∉({9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (9:Fin 12)∉({10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (10:Fin 12)∉({11}:Finset (Fin 12))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v4:v 4=(5/6:ℝ)*(y 0) + (15/22:ℝ)*(y 1) + (73/132:ℝ)*(y 2) + (881/1980:ℝ)*(y 3) + (16/45:ℝ)*(y 4) + (28/99:ℝ)*(y 5) + (89/396:ℝ)*(y 6) + (71/396:ℝ)*(y 7) + (13/90:ℝ)*(y 8) + (13/110:ℝ)*(y 9) + (13/132:ℝ)*(y 10) + (1/12:ℝ)*(y 11):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 3 (by simp)
    change v 4=subsetAvg univ 4 (fun T=>F (top c T)-B)+v 3 at H
    linarith only [H,w4,v3]
  have w5:subsetAvg (univ:Finset (Fin 12)) 5 (fun T=>F (top c T)-B)=(5/12:ℝ)*(y 0) + (35/132:ℝ)*(y 1) + (7/44:ℝ)*(y 2) + (35/396:ℝ)*(y 3) + (35/792:ℝ)*(y 4) + (5/264:ℝ)*(y 5) + (5/792:ℝ)*(y 6) + (1/792:ℝ)*(y 7):=by
    rw [averaged_rank_max c sorted F B 4]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 12)∉({1,2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (1:Fin 12)∉({2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (2:Fin 12)∉({3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (3:Fin 12)∉({4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (4:Fin 12)∉({5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (5:Fin 12)∉({6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (6:Fin 12)∉({7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (7:Fin 12)∉({8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (8:Fin 12)∉({9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (9:Fin 12)∉({10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (10:Fin 12)∉({11}:Finset (Fin 12))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v5:v 5=(5/4:ℝ)*(y 0) + (125/132:ℝ)*(y 1) + (47/66:ℝ)*(y 2) + (8/15:ℝ)*(y 3) + (1583/3960:ℝ)*(y 4) + (239/792:ℝ)*(y 5) + (61/264:ℝ)*(y 6) + (13/72:ℝ)*(y 7) + (13/90:ℝ)*(y 8) + (13/110:ℝ)*(y 9) + (13/132:ℝ)*(y 10) + (1/12:ℝ)*(y 11):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 4 (by simp)
    change v 5=subsetAvg univ 5 (fun T=>F (top c T)-B)+v 4 at H
    linarith only [H,w5,v4]
  have w6:subsetAvg (univ:Finset (Fin 12)) 6 (fun T=>F (top c T)-B)=(1/2:ℝ)*(y 0) + (3/11:ℝ)*(y 1) + (3/22:ℝ)*(y 2) + (2/33:ℝ)*(y 3) + (1/44:ℝ)*(y 4) + (1/154:ℝ)*(y 5) + (1/924:ℝ)*(y 6):=by
    rw [averaged_rank_max c sorted F B 5]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 12)∉({1,2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (1:Fin 12)∉({2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (2:Fin 12)∉({3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (3:Fin 12)∉({4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (4:Fin 12)∉({5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (5:Fin 12)∉({6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (6:Fin 12)∉({7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (7:Fin 12)∉({8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (8:Fin 12)∉({9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (9:Fin 12)∉({10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (10:Fin 12)∉({11}:Finset (Fin 12))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v6:v 6=(7/4:ℝ)*(y 0) + (161/132:ℝ)*(y 1) + (28/33:ℝ)*(y 2) + (98/165:ℝ)*(y 3) + (1673/3960:ℝ)*(y 4) + (1709/5544:ℝ)*(y 5) + (13/56:ℝ)*(y 6) + (13/72:ℝ)*(y 7) + (13/90:ℝ)*(y 8) + (13/110:ℝ)*(y 9) + (13/132:ℝ)*(y 10) + (1/12:ℝ)*(y 11):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 5 (by simp)
    change v 6=subsetAvg univ 6 (fun T=>F (top c T)-B)+v 5 at H
    linarith only [H,w6,v5]
  have w7:subsetAvg (univ:Finset (Fin 12)) 7 (fun T=>F (top c T)-B)=(7/12:ℝ)*(y 0) + (35/132:ℝ)*(y 1) + (7/66:ℝ)*(y 2) + (7/198:ℝ)*(y 3) + (7/792:ℝ)*(y 4) + (1/792:ℝ)*(y 5):=by
    rw [averaged_rank_max c sorted F B 6]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 12)∉({1,2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (1:Fin 12)∉({2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (2:Fin 12)∉({3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (3:Fin 12)∉({4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (4:Fin 12)∉({5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (5:Fin 12)∉({6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (6:Fin 12)∉({7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (7:Fin 12)∉({8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (8:Fin 12)∉({9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (9:Fin 12)∉({10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (10:Fin 12)∉({11}:Finset (Fin 12))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v7:v 7=(7/3:ℝ)*(y 0) + (49/33:ℝ)*(y 1) + (21/22:ℝ)*(y 2) + (623/990:ℝ)*(y 3) + (427/990:ℝ)*(y 4) + (13/42:ℝ)*(y 5) + (13/56:ℝ)*(y 6) + (13/72:ℝ)*(y 7) + (13/90:ℝ)*(y 8) + (13/110:ℝ)*(y 9) + (13/132:ℝ)*(y 10) + (1/12:ℝ)*(y 11):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 6 (by simp)
    change v 7=subsetAvg univ 7 (fun T=>F (top c T)-B)+v 6 at H
    linarith only [H,w7,v6]
  have w8:subsetAvg (univ:Finset (Fin 12)) 8 (fun T=>F (top c T)-B)=(2/3:ℝ)*(y 0) + (8/33:ℝ)*(y 1) + (4/55:ℝ)*(y 2) + (8/495:ℝ)*(y 3) + (1/495:ℝ)*(y 4):=by
    rw [averaged_rank_max c sorted F B 7]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 12)∉({1,2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (1:Fin 12)∉({2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (2:Fin 12)∉({3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (3:Fin 12)∉({4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (4:Fin 12)∉({5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (5:Fin 12)∉({6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (6:Fin 12)∉({7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (7:Fin 12)∉({8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (8:Fin 12)∉({9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (9:Fin 12)∉({10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (10:Fin 12)∉({11}:Finset (Fin 12))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v8:v 8=3*(y 0) + (19/11:ℝ)*(y 1) + (113/110:ℝ)*(y 2) + (71/110:ℝ)*(y 3) + (13/30:ℝ)*(y 4) + (13/42:ℝ)*(y 5) + (13/56:ℝ)*(y 6) + (13/72:ℝ)*(y 7) + (13/90:ℝ)*(y 8) + (13/110:ℝ)*(y 9) + (13/132:ℝ)*(y 10) + (1/12:ℝ)*(y 11):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 7 (by simp)
    change v 8=subsetAvg univ 8 (fun T=>F (top c T)-B)+v 7 at H
    linarith only [H,w8,v7]
  have w9:subsetAvg (univ:Finset (Fin 12)) 9 (fun T=>F (top c T)-B)=(3/4:ℝ)*(y 0) + (9/44:ℝ)*(y 1) + (9/220:ℝ)*(y 2) + (1/220:ℝ)*(y 3):=by
    rw [averaged_rank_max c sorted F B 8]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 12)∉({1,2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (1:Fin 12)∉({2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (2:Fin 12)∉({3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (3:Fin 12)∉({4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (4:Fin 12)∉({5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (5:Fin 12)∉({6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (6:Fin 12)∉({7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (7:Fin 12)∉({8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (8:Fin 12)∉({9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (9:Fin 12)∉({10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (10:Fin 12)∉({11}:Finset (Fin 12))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v9:v 9=(15/4:ℝ)*(y 0) + (85/44:ℝ)*(y 1) + (47/44:ℝ)*(y 2) + (13/20:ℝ)*(y 3) + (13/30:ℝ)*(y 4) + (13/42:ℝ)*(y 5) + (13/56:ℝ)*(y 6) + (13/72:ℝ)*(y 7) + (13/90:ℝ)*(y 8) + (13/110:ℝ)*(y 9) + (13/132:ℝ)*(y 10) + (1/12:ℝ)*(y 11):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 8 (by simp)
    change v 9=subsetAvg univ 9 (fun T=>F (top c T)-B)+v 8 at H
    linarith only [H,w9,v8]
  have w10:subsetAvg (univ:Finset (Fin 12)) 10 (fun T=>F (top c T)-B)=(5/6:ℝ)*(y 0) + (5/33:ℝ)*(y 1) + (1/66:ℝ)*(y 2):=by
    rw [averaged_rank_max c sorted F B 9]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 12)∉({1,2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (1:Fin 12)∉({2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (2:Fin 12)∉({3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (3:Fin 12)∉({4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (4:Fin 12)∉({5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (5:Fin 12)∉({6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (6:Fin 12)∉({7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (7:Fin 12)∉({8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (8:Fin 12)∉({9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (9:Fin 12)∉({10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (10:Fin 12)∉({11}:Finset (Fin 12))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v10:v 10=(55/12:ℝ)*(y 0) + (25/12:ℝ)*(y 1) + (13/12:ℝ)*(y 2) + (13/20:ℝ)*(y 3) + (13/30:ℝ)*(y 4) + (13/42:ℝ)*(y 5) + (13/56:ℝ)*(y 6) + (13/72:ℝ)*(y 7) + (13/90:ℝ)*(y 8) + (13/110:ℝ)*(y 9) + (13/132:ℝ)*(y 10) + (1/12:ℝ)*(y 11):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 9 (by simp)
    change v 10=subsetAvg univ 10 (fun T=>F (top c T)-B)+v 9 at H
    linarith only [H,w10,v9]
  have w11:subsetAvg (univ:Finset (Fin 12)) 11 (fun T=>F (top c T)-B)=(11/12:ℝ)*(y 0) + (1/12:ℝ)*(y 1):=by
    rw [averaged_rank_max c sorted F B 10]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 12)∉({1,2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (1:Fin 12)∉({2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (2:Fin 12)∉({3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (3:Fin 12)∉({4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (4:Fin 12)∉({5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (5:Fin 12)∉({6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (6:Fin 12)∉({7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (7:Fin 12)∉({8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (8:Fin 12)∉({9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (9:Fin 12)∉({10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (10:Fin 12)∉({11}:Finset (Fin 12))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v11:v 11=(11/2:ℝ)*(y 0) + (13/6:ℝ)*(y 1) + (13/12:ℝ)*(y 2) + (13/20:ℝ)*(y 3) + (13/30:ℝ)*(y 4) + (13/42:ℝ)*(y 5) + (13/56:ℝ)*(y 6) + (13/72:ℝ)*(y 7) + (13/90:ℝ)*(y 8) + (13/110:ℝ)*(y 9) + (13/132:ℝ)*(y 10) + (1/12:ℝ)*(y 11):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 10 (by simp)
    change v 11=subsetAvg univ 11 (fun T=>F (top c T)-B)+v 10 at H
    linarith only [H,w11,v10]
  have w12:subsetAvg (univ:Finset (Fin 12)) 12 (fun T=>F (top c T)-B)=(y 0):=by
    rw [averaged_rank_max c sorted F B 11]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 12)∉({1,2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (1:Fin 12)∉({2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (2:Fin 12)∉({3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (3:Fin 12)∉({4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (4:Fin 12)∉({5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (5:Fin 12)∉({6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (6:Fin 12)∉({7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (7:Fin 12)∉({8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (8:Fin 12)∉({9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (9:Fin 12)∉({10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (10:Fin 12)∉({11}:Finset (Fin 12))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v12:v 12=(13/2:ℝ)*(y 0) + (13/6:ℝ)*(y 1) + (13/12:ℝ)*(y 2) + (13/20:ℝ)*(y 3) + (13/30:ℝ)*(y 4) + (13/42:ℝ)*(y 5) + (13/56:ℝ)*(y 6) + (13/72:ℝ)*(y 7) + (13/90:ℝ)*(y 8) + (13/110:ℝ)*(y 9) + (13/132:ℝ)*(y 10) + (1/12:ℝ)*(y 11):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 11 (by simp)
    change v 12=subsetAvg univ 12 (fun T=>F (top c T)-B)+v 11 at H
    linarith only [H,w12,v11]
  have row3:-1*(F B) + 3*(x 0) + 2*(y 0)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 0)) (bounds 0 (mem_univ _)) muB (act 0)).2.2.2]
  have row6:-1*(y 0) + (y 1)≤0:=by
    have Q:(c 1:ℝ)≤c 0:=by exact_mod_cast sorted (by decide : (0:Fin 12)≤1)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row7:-1*(F 0) + (x 1) + (y 1)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 1))]
  have row8:-1*B + (F 0) + (x 1)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 1:ℝ)]
  have row10:-1*(F B) + 3*(x 1) + 2*(y 1)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 1)) (bounds 1 (mem_univ _)) muB (act 1)).2.2.2]
  have row14:-1*(F 0) + (x 2) + (y 2)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 2))]
  have row20:-1*(y 2) + (y 3)≤0:=by
    have Q:(c 3:ℝ)≤c 2:=by exact_mod_cast sorted (by decide : (2:Fin 12)≤3)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row21:-1*(F 0) + (x 3) + (y 3)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 3))]
  have row23:-1*B + 2*(x 3) + (y 3)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 3)) (bounds 3 (mem_univ _)) muB (act 3)).2.2.1]
  have row26:(x 3) + -1*(x 4)≤0:=by
    have Q:(c 4:ℝ)≤c 3:=by exact_mod_cast sorted (by decide : (3:Fin 12)≤4)
    dsimp [x,deficit]
    linarith only [max_le_max_right (F 0) Q]
  have row31:-1*(F B) + 3*(x 4) + 2*(y 4)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 4)) (bounds 4 (mem_univ _)) muB (act 4)).2.2.2]
  have row35:-1*(F 0) + (x 5) + (y 5)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 5))]
  have row38:-1*(F B) + 3*(x 5) + 2*(y 5)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 5)) (bounds 5 (mem_univ _)) muB (act 5)).2.2.2]
  have row43:-1*B + (F 0) + (x 6)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 6:ℝ)]
  have row45:-1*(F B) + 3*(x 6) + 2*(y 6)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 6)) (bounds 6 (mem_univ _)) muB (act 6)).2.2.2]
  have row50:-1*B + (F 0) + (x 7)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 7:ℝ)]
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
  have row70:-1*(F 0) + (x 10) + (y 10)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 10))]
  have row71:-1*B + (F 0) + (x 10)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 10:ℝ)]
  have row78:-1*B + (F 0) + (x 11)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 11:ℝ)]
  have row80:-1*(F B) + 3*(x 11) + 2*(y 11)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 11)) (bounds 11 (mem_univ _)) muB (act 11)).2.2.2]
  have avgX:xAvg F B c univ=(1/12:ℝ)*(x 0) + (1/12:ℝ)*(x 1) + (1/12:ℝ)*(x 2) + (1/12:ℝ)*(x 3) + (1/12:ℝ)*(x 4) + (1/12:ℝ)*(x 5) + (1/12:ℝ)*(x 6) + (1/12:ℝ)*(x 7) + (1/12:ℝ)*(x 8) + (1/12:ℝ)*(x 9) + (1/12:ℝ)*(x 10) + (1/12:ℝ)*(x 11):=by
    unfold xAvg average
    simp only [card_univ,Fintype.card_fin]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 12)∉({1,2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (1:Fin 12)∉({2,3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (2:Fin 12)∉({3,4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (3:Fin 12)∉({4,5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (4:Fin 12)∉({5,6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (5:Fin 12)∉({6,7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (6:Fin 12)∉({7,8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (7:Fin 12)∉({8,9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (8:Fin 12)∉({9,10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (9:Fin 12)∉({10,11}:Finset (Fin 12))),Finset.sum_insert (by decide : (10:Fin 12)∉({11}:Finset (Fin 12))),Finset.sum_singleton]
    norm_num [x] <;> ring
  have row83:(-1/12:ℝ)*(y 0) + (-1/12:ℝ)*(y 1) + (-1/12:ℝ)*(y 2) + (-1/12:ℝ)*(y 3) + (-1/12:ℝ)*(y 4) + (-1/12:ℝ)*(y 5) + (-1/12:ℝ)*(y 6) + (-1/12:ℝ)*(y 7) + (-1/12:ℝ)*(y 8) + (-1/12:ℝ)*(y 9) + (-1/12:ℝ)*(y 10) + (-1/12:ℝ)*(y 11) + (g 1)≤0:=by
    have A:=averaged_G_le_V M 1
    change g 1≤v 1 at A
    rw [v1] at A
    linarith only [A]
  have row85:(-1/4:ℝ)*(y 0) + (-31/132:ℝ)*(y 1) + (-29/132:ℝ)*(y 2) + (-9/44:ℝ)*(y 3) + (-25/132:ℝ)*(y 4) + (-23/132:ℝ)*(y 5) + (-7/44:ℝ)*(y 6) + (-19/132:ℝ)*(y 7) + (-17/132:ℝ)*(y 8) + (-5/44:ℝ)*(y 9) + (-13/132:ℝ)*(y 10) + (-1/12:ℝ)*(y 11) + (g 2)≤0:=by
    have A:=averaged_G_le_V M 2
    change g 2≤v 2 at A
    rw [v2] at A
    linarith only [A]
  have row87:(-1/2:ℝ)*(y 0) + (-29/66:ℝ)*(y 1) + (-23/60:ℝ)*(y 2) + (-73/220:ℝ)*(y 3) + (-47/165:ℝ)*(y 4) + (-8/33:ℝ)*(y 5) + (-9/44:ℝ)*(y 6) + (-113/660:ℝ)*(y 7) + (-47/330:ℝ)*(y 8) + (-13/110:ℝ)*(y 9) + (-13/132:ℝ)*(y 10) + (-1/12:ℝ)*(y 11) + (g 3)≤0:=by
    have A:=averaged_G_le_V M 3
    change g 3≤v 3 at A
    rw [v3] at A
    linarith only [A]
  have row88:(-1/12:ℝ)*(x 0) + (-1/12:ℝ)*(x 1) + (-1/12:ℝ)*(x 2) + (-1/12:ℝ)*(x 3) + (-1/12:ℝ)*(x 4) + (-1/12:ℝ)*(x 5) + (-1/12:ℝ)*(x 6) + (-1/12:ℝ)*(x 7) + (-1/12:ℝ)*(x 8) + (-1/12:ℝ)*(x 9) + (-1/12:ℝ)*(x 10) + (-1/12:ℝ)*(x 11) + (g 4)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 4 (by decide) (by simp)
    change g 4≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row89:(-5/6:ℝ)*(y 0) + (-15/22:ℝ)*(y 1) + (-73/132:ℝ)*(y 2) + (-881/1980:ℝ)*(y 3) + (-16/45:ℝ)*(y 4) + (-28/99:ℝ)*(y 5) + (-89/396:ℝ)*(y 6) + (-71/396:ℝ)*(y 7) + (-13/90:ℝ)*(y 8) + (-13/110:ℝ)*(y 9) + (-13/132:ℝ)*(y 10) + (-1/12:ℝ)*(y 11) + (g 4)≤0:=by
    have A:=averaged_G_le_V M 4
    change g 4≤v 4 at A
    rw [v4] at A
    linarith only [A]
  have row90:(-1/12:ℝ)*(x 0) + (-1/12:ℝ)*(x 1) + (-1/12:ℝ)*(x 2) + (-1/12:ℝ)*(x 3) + (-1/12:ℝ)*(x 4) + (-1/12:ℝ)*(x 5) + (-1/12:ℝ)*(x 6) + (-1/12:ℝ)*(x 7) + (-1/12:ℝ)*(x 8) + (-1/12:ℝ)*(x 9) + (-1/12:ℝ)*(x 10) + (-1/12:ℝ)*(x 11) + (g 5)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 5 (by decide) (by simp)
    change g 5≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row92:(-1/12:ℝ)*(x 0) + (-1/12:ℝ)*(x 1) + (-1/12:ℝ)*(x 2) + (-1/12:ℝ)*(x 3) + (-1/12:ℝ)*(x 4) + (-1/12:ℝ)*(x 5) + (-1/12:ℝ)*(x 6) + (-1/12:ℝ)*(x 7) + (-1/12:ℝ)*(x 8) + (-1/12:ℝ)*(x 9) + (-1/12:ℝ)*(x 10) + (-1/12:ℝ)*(x 11) + (g 6)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 6 (by decide) (by simp)
    change g 6≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row94:(-1/12:ℝ)*(x 0) + (-1/12:ℝ)*(x 1) + (-1/12:ℝ)*(x 2) + (-1/12:ℝ)*(x 3) + (-1/12:ℝ)*(x 4) + (-1/12:ℝ)*(x 5) + (-1/12:ℝ)*(x 6) + (-1/12:ℝ)*(x 7) + (-1/12:ℝ)*(x 8) + (-1/12:ℝ)*(x 9) + (-1/12:ℝ)*(x 10) + (-1/12:ℝ)*(x 11) + (g 7)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 7 (by decide) (by simp)
    change g 7≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row96:(-1/12:ℝ)*(x 0) + (-1/12:ℝ)*(x 1) + (-1/12:ℝ)*(x 2) + (-1/12:ℝ)*(x 3) + (-1/12:ℝ)*(x 4) + (-1/12:ℝ)*(x 5) + (-1/12:ℝ)*(x 6) + (-1/12:ℝ)*(x 7) + (-1/12:ℝ)*(x 8) + (-1/12:ℝ)*(x 9) + (-1/12:ℝ)*(x 10) + (-1/12:ℝ)*(x 11) + (g 8)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 8 (by decide) (by simp)
    change g 8≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row98:(-1/12:ℝ)*(x 0) + (-1/12:ℝ)*(x 1) + (-1/12:ℝ)*(x 2) + (-1/12:ℝ)*(x 3) + (-1/12:ℝ)*(x 4) + (-1/12:ℝ)*(x 5) + (-1/12:ℝ)*(x 6) + (-1/12:ℝ)*(x 7) + (-1/12:ℝ)*(x 8) + (-1/12:ℝ)*(x 9) + (-1/12:ℝ)*(x 10) + (-1/12:ℝ)*(x 11) + (g 9)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 9 (by decide) (by simp)
    change g 9≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row100:(-1/12:ℝ)*(x 0) + (-1/12:ℝ)*(x 1) + (-1/12:ℝ)*(x 2) + (-1/12:ℝ)*(x 3) + (-1/12:ℝ)*(x 4) + (-1/12:ℝ)*(x 5) + (-1/12:ℝ)*(x 6) + (-1/12:ℝ)*(x 7) + (-1/12:ℝ)*(x 8) + (-1/12:ℝ)*(x 9) + (-1/12:ℝ)*(x 10) + (-1/12:ℝ)*(x 11) + (g 10)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 10 (by decide) (by simp)
    change g 10≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row102:(-1/12:ℝ)*(x 0) + (-1/12:ℝ)*(x 1) + (-1/12:ℝ)*(x 2) + (-1/12:ℝ)*(x 3) + (-1/12:ℝ)*(x 4) + (-1/12:ℝ)*(x 5) + (-1/12:ℝ)*(x 6) + (-1/12:ℝ)*(x 7) + (-1/12:ℝ)*(x 8) + (-1/12:ℝ)*(x 9) + (-1/12:ℝ)*(x 10) + (-1/12:ℝ)*(x 11) + (g 11)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 11 (by decide) (by simp)
    change g 11≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row104:(-1/12:ℝ)*(x 0) + (-1/12:ℝ)*(x 1) + (-1/12:ℝ)*(x 2) + (-1/12:ℝ)*(x 3) + (-1/12:ℝ)*(x 4) + (-1/12:ℝ)*(x 5) + (-1/12:ℝ)*(x 6) + (-1/12:ℝ)*(x 7) + (-1/12:ℝ)*(x 8) + (-1/12:ℝ)*(x 9) + (-1/12:ℝ)*(x 10) + (-1/12:ℝ)*(x 11) + (g 12)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 12 (by decide) (by simp)
    change g 12≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have cert:=avg_active_12_dual B (F B) (F 0) x y g row3 row6 row7 row8 row10 row14 row20 row21 row23 row26 row31 row35 row38 row43 row45 row50 row52 row57 row59 row64 row66 row70 row71 row78 row80 row83 row85 row87 row88 row89 row90 row92 row94 row96 row98 row100 row102 row104
  have E:=averaged_E_sum M muB 12 (by simp)
  have D:=averaged_D_sum M hF muB bounds 12 (by simp)
  have eFull:subsetAvg (univ:Finset (Fin 12)) 12 (subsetE M)=subsetE M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 12)) (subsetE M)
  have dFull:subsetAvg (univ:Finset (Fin 12)) 12 (subsetD M)=subsetD M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 12)) (subsetD M)
  rw [eFull] at E
  rw [dFull] at D
  change subsetE M univ=∑ j∈range 12,v (j+1) at E
  change subsetD M univ=∑ j∈range 12,g (j+1) at D
  simp only [sum_range_succ,sum_range_zero,zero_add] at E D
  rw [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12] at E
  unfold subsetE base at E
  unfold subsetD at D
  norm_num at E D
  linarith only [E,D,cert]

#print axioms avg_active_12_dual
#print axioms average_exact_active_12_sorted
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

theorem active_12_exact_bound (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)(card:S.card=12)
    (active:∀ i∈S,B≤F (c i)):
    2129*M.RB S≤2171*M.HB S:=by
  obtain ⟨v,hv,sort⟩:=descending_enumeration c 12 S card
  have vu:(univ:Finset (Fin 12)).map v⊆U:=by rw [hv]; exact hs
  let Q:=restrictRecurrences M v vu
  have vb:∀ i∈(univ:Finset (Fin 12)),((c∘v) i:ℝ)≤B:=by
    intro i hi
    apply bounds (v i);apply hs
    rw [←hv];exact mem_map.mpr ⟨i,hi,rfl⟩
  have va:∀ i:Fin 12, B≤F ((c∘v) i):=by
    intro i;apply active (v i);rw [←hv];exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have H:=average_exact_active_12_sorted Q hF muB vb va sort
  change 2129*M.RB (univ.map v)≤2171*M.HB (univ.map v) at H
  rwa [hv] at H

theorem active_12_pruned_bound (M:Recurrences F c B U)(hF:StageShape F)
    (B0:0≤B)(bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)
    (card:(activeSet F B c S).card=12):
    2129*M.RB S≤2171*M.HB S:=by
  rcases le_or_gt B (F 0) with h|h
  · have E:=high_mean_full_eq M hF h bounds S hs
    have H:=B0.trans (hb_ge M hF S hs)
    linarith only [E,H]
  · have R:=rb_eq_prune M hF S hs
    have H:=hb_ge_prune M hF bounds S hs
    have A:=active_12_exact_bound M hF h.le bounds (activeSet F B c S) ((active_subset S).trans hs) card
      (fun i hi=>(active_mem S i).mp hi |>.2)
    linarith only [R,H,A]

theorem actual_integrable_12_active {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x→(c i:ℝ)≤(c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let G:=oneRandomStages F c x
    (activeSet F B c U).card=12 → 2129*revealedOrder G≤2171*hiddenOrder G:=by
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
  have H:=active_12_pruned_bound Q shape (NNReal.coe_nonneg _) ub U Subset.rfl card
  change 2129*revTest G id (insert b (insert x U))≤2171*hidSet G (insert b (insert x U)) at H
  have E:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by
    ext i; simp [U];tauto
  rw [E] at H
  change 2129*revealedOrder G≤2171*hiddenOrder G
  simpa [revTest,hidSet,revealedOrder,hiddenOrder] using H

#print axioms active_12_exact_bound
#print axioms active_12_pruned_bound
#print axioms actual_integrable_12_active


end
end HeterogeneousSure
end OrderValue
