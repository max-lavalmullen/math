import MathProofs.OrderValueActiveCounts.AverageActiveRecurrences
import MathProofs.OrderValueActiveCounts.SortedRecurrences
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0

/-- Rational finite-dimensional dual; abstract variables avoid
unfolding the stopping recurrences in the algebraic proof. -/
theorem avg_active_14_dual (B C μ:ℝ)(x y:Fin 14→ℝ)(g:ℕ→ℝ)
    (row0:-1*μ + (x 0) + (y 0)≤0)
    (row6:-1*(y 0) + (y 1)≤0)
    (row7:-1*μ + (x 1) + (y 1)≤0)
    (row10:-1*C + 3*(x 1) + 2*(y 1)≤0)
    (row13:-1*(y 1) + (y 2)≤0)
    (row17:-1*C + 3*(x 2) + 2*(y 2)≤0)
    (row19:(x 2) + -1*(x 3)≤0)
    (row24:-1*C + 3*(x 3) + 2*(y 3)≤0)
    (row28:-1*μ + (x 4) + (y 4)≤0)
    (row31:-1*C + 3*(x 4) + 2*(y 4)≤0)
    (row35:-1*μ + (x 5) + (y 5)≤0)
    (row37:-1*B + 2*(x 5) + (y 5)≤0)
    (row38:-1*C + 3*(x 5) + 2*(y 5)≤0)
    (row43:-1*B + μ + (x 6)≤0)
    (row45:-1*C + 3*(x 6) + 2*(y 6)≤0)
    (row50:-1*B + μ + (x 7)≤0)
    (row52:-1*C + 3*(x 7) + 2*(y 7)≤0)
    (row56:-1*μ + (x 8) + (y 8)≤0)
    (row57:-1*B + μ + (x 8)≤0)
    (row64:-1*B + μ + (x 9)≤0)
    (row66:-1*C + 3*(x 9) + 2*(y 9)≤0)
    (row71:-1*B + μ + (x 10)≤0)
    (row73:-1*C + 3*(x 10) + 2*(y 10)≤0)
    (row78:-1*B + μ + (x 11)≤0)
    (row80:-1*C + 3*(x 11) + 2*(y 11)≤0)
    (row85:-1*B + μ + (x 12)≤0)
    (row87:-1*C + 3*(x 12) + 2*(y 12)≤0)
    (row92:-1*B + μ + (x 13)≤0)
    (row94:-1*C + 3*(x 13) + 2*(y 13)≤0)
    (row97:(-1/14:ℝ)*(y 0) + (-1/14:ℝ)*(y 1) + (-1/14:ℝ)*(y 2) + (-1/14:ℝ)*(y 3) + (-1/14:ℝ)*(y 4) + (-1/14:ℝ)*(y 5) + (-1/14:ℝ)*(y 6) + (-1/14:ℝ)*(y 7) + (-1/14:ℝ)*(y 8) + (-1/14:ℝ)*(y 9) + (-1/14:ℝ)*(y 10) + (-1/14:ℝ)*(y 11) + (-1/14:ℝ)*(y 12) + (-1/14:ℝ)*(y 13) + (g 1)≤0)
    (row99:(-3/14:ℝ)*(y 0) + (-37/182:ℝ)*(y 1) + (-5/26:ℝ)*(y 2) + (-33/182:ℝ)*(y 3) + (-31/182:ℝ)*(y 4) + (-29/182:ℝ)*(y 5) + (-27/182:ℝ)*(y 6) + (-25/182:ℝ)*(y 7) + (-23/182:ℝ)*(y 8) + (-3/26:ℝ)*(y 9) + (-19/182:ℝ)*(y 10) + (-17/182:ℝ)*(y 11) + (-15/182:ℝ)*(y 12) + (-1/14:ℝ)*(y 13) + (g 2)≤0)
    (row101:(-3/7:ℝ)*(y 0) + (-5/13:ℝ)*(y 1) + (-125/364:ℝ)*(y 2) + (-111/364:ℝ)*(y 3) + (-7/26:ℝ)*(y 4) + (-43/182:ℝ)*(y 5) + (-75/364:ℝ)*(y 6) + (-5/28:ℝ)*(y 7) + (-2/13:ℝ)*(y 8) + (-12/91:ℝ)*(y 9) + (-41/364:ℝ)*(y 10) + (-5/52:ℝ)*(y 11) + (-15/182:ℝ)*(y 12) + (-1/14:ℝ)*(y 13) + (g 3)≤0)
    (row102:(-1/14:ℝ)*(x 0) + (-1/14:ℝ)*(x 1) + (-1/14:ℝ)*(x 2) + (-1/14:ℝ)*(x 3) + (-1/14:ℝ)*(x 4) + (-1/14:ℝ)*(x 5) + (-1/14:ℝ)*(x 6) + (-1/14:ℝ)*(x 7) + (-1/14:ℝ)*(x 8) + (-1/14:ℝ)*(x 9) + (-1/14:ℝ)*(x 10) + (-1/14:ℝ)*(x 11) + (-1/14:ℝ)*(x 12) + (-1/14:ℝ)*(x 13) + (g 4)≤0)
    (row103:(-5/7:ℝ)*(y 0) + (-55/91:ℝ)*(y 1) + (-185/364:ℝ)*(y 2) + (-243/572:ℝ)*(y 3) + (-101/286:ℝ)*(y 4) + (-45/154:ℝ)*(y 5) + (-965/4004:ℝ)*(y 6) + (-795/4004:ℝ)*(y 7) + (-164/1001:ℝ)*(y 8) + (-136/1001:ℝ)*(y 9) + (-5/44:ℝ)*(y 10) + (-5/52:ℝ)*(y 11) + (-15/182:ℝ)*(y 12) + (-1/14:ℝ)*(y 13) + (g 4)≤0)
    (row104:(-1/14:ℝ)*(x 0) + (-1/14:ℝ)*(x 1) + (-1/14:ℝ)*(x 2) + (-1/14:ℝ)*(x 3) + (-1/14:ℝ)*(x 4) + (-1/14:ℝ)*(x 5) + (-1/14:ℝ)*(x 6) + (-1/14:ℝ)*(x 7) + (-1/14:ℝ)*(x 8) + (-1/14:ℝ)*(x 9) + (-1/14:ℝ)*(x 10) + (-1/14:ℝ)*(x 11) + (-1/14:ℝ)*(x 12) + (-1/14:ℝ)*(x 13) + (g 5)≤0)
    (row106:(-1/14:ℝ)*(x 0) + (-1/14:ℝ)*(x 1) + (-1/14:ℝ)*(x 2) + (-1/14:ℝ)*(x 3) + (-1/14:ℝ)*(x 4) + (-1/14:ℝ)*(x 5) + (-1/14:ℝ)*(x 6) + (-1/14:ℝ)*(x 7) + (-1/14:ℝ)*(x 8) + (-1/14:ℝ)*(x 9) + (-1/14:ℝ)*(x 10) + (-1/14:ℝ)*(x 11) + (-1/14:ℝ)*(x 12) + (-1/14:ℝ)*(x 13) + (g 6)≤0)
    (row108:(-1/14:ℝ)*(x 0) + (-1/14:ℝ)*(x 1) + (-1/14:ℝ)*(x 2) + (-1/14:ℝ)*(x 3) + (-1/14:ℝ)*(x 4) + (-1/14:ℝ)*(x 5) + (-1/14:ℝ)*(x 6) + (-1/14:ℝ)*(x 7) + (-1/14:ℝ)*(x 8) + (-1/14:ℝ)*(x 9) + (-1/14:ℝ)*(x 10) + (-1/14:ℝ)*(x 11) + (-1/14:ℝ)*(x 12) + (-1/14:ℝ)*(x 13) + (g 7)≤0)
    (row110:(-1/14:ℝ)*(x 0) + (-1/14:ℝ)*(x 1) + (-1/14:ℝ)*(x 2) + (-1/14:ℝ)*(x 3) + (-1/14:ℝ)*(x 4) + (-1/14:ℝ)*(x 5) + (-1/14:ℝ)*(x 6) + (-1/14:ℝ)*(x 7) + (-1/14:ℝ)*(x 8) + (-1/14:ℝ)*(x 9) + (-1/14:ℝ)*(x 10) + (-1/14:ℝ)*(x 11) + (-1/14:ℝ)*(x 12) + (-1/14:ℝ)*(x 13) + (g 8)≤0)
    (row112:(-1/14:ℝ)*(x 0) + (-1/14:ℝ)*(x 1) + (-1/14:ℝ)*(x 2) + (-1/14:ℝ)*(x 3) + (-1/14:ℝ)*(x 4) + (-1/14:ℝ)*(x 5) + (-1/14:ℝ)*(x 6) + (-1/14:ℝ)*(x 7) + (-1/14:ℝ)*(x 8) + (-1/14:ℝ)*(x 9) + (-1/14:ℝ)*(x 10) + (-1/14:ℝ)*(x 11) + (-1/14:ℝ)*(x 12) + (-1/14:ℝ)*(x 13) + (g 9)≤0)
    (row114:(-1/14:ℝ)*(x 0) + (-1/14:ℝ)*(x 1) + (-1/14:ℝ)*(x 2) + (-1/14:ℝ)*(x 3) + (-1/14:ℝ)*(x 4) + (-1/14:ℝ)*(x 5) + (-1/14:ℝ)*(x 6) + (-1/14:ℝ)*(x 7) + (-1/14:ℝ)*(x 8) + (-1/14:ℝ)*(x 9) + (-1/14:ℝ)*(x 10) + (-1/14:ℝ)*(x 11) + (-1/14:ℝ)*(x 12) + (-1/14:ℝ)*(x 13) + (g 10)≤0)
    (row116:(-1/14:ℝ)*(x 0) + (-1/14:ℝ)*(x 1) + (-1/14:ℝ)*(x 2) + (-1/14:ℝ)*(x 3) + (-1/14:ℝ)*(x 4) + (-1/14:ℝ)*(x 5) + (-1/14:ℝ)*(x 6) + (-1/14:ℝ)*(x 7) + (-1/14:ℝ)*(x 8) + (-1/14:ℝ)*(x 9) + (-1/14:ℝ)*(x 10) + (-1/14:ℝ)*(x 11) + (-1/14:ℝ)*(x 12) + (-1/14:ℝ)*(x 13) + (g 11)≤0)
    (row118:(-1/14:ℝ)*(x 0) + (-1/14:ℝ)*(x 1) + (-1/14:ℝ)*(x 2) + (-1/14:ℝ)*(x 3) + (-1/14:ℝ)*(x 4) + (-1/14:ℝ)*(x 5) + (-1/14:ℝ)*(x 6) + (-1/14:ℝ)*(x 7) + (-1/14:ℝ)*(x 8) + (-1/14:ℝ)*(x 9) + (-1/14:ℝ)*(x 10) + (-1/14:ℝ)*(x 11) + (-1/14:ℝ)*(x 12) + (-1/14:ℝ)*(x 13) + (g 12)≤0)
    (row120:(-1/14:ℝ)*(x 0) + (-1/14:ℝ)*(x 1) + (-1/14:ℝ)*(x 2) + (-1/14:ℝ)*(x 3) + (-1/14:ℝ)*(x 4) + (-1/14:ℝ)*(x 5) + (-1/14:ℝ)*(x 6) + (-1/14:ℝ)*(x 7) + (-1/14:ℝ)*(x 8) + (-1/14:ℝ)*(x 9) + (-1/14:ℝ)*(x 10) + (-1/14:ℝ)*(x 11) + (-1/14:ℝ)*(x 12) + (-1/14:ℝ)*(x 13) + (g 13)≤0)
    (row122:(-1/14:ℝ)*(x 0) + (-1/14:ℝ)*(x 1) + (-1/14:ℝ)*(x 2) + (-1/14:ℝ)*(x 3) + (-1/14:ℝ)*(x 4) + (-1/14:ℝ)*(x 5) + (-1/14:ℝ)*(x 6) + (-1/14:ℝ)*(x 7) + (-1/14:ℝ)*(x 8) + (-1/14:ℝ)*(x 9) + (-1/14:ℝ)*(x 10) + (-1/14:ℝ)*(x 11) + (-1/14:ℝ)*(x 12) + (-1/14:ℝ)*(x 13) + (g 14)≤0)
    : (-5/573:ℝ)*B + (-5/573:ℝ)*C + (-5/1719:ℝ)*(y 0) + (-5/3438:ℝ)*(y 1) + (-1/1146:ℝ)*(y 2) + (-1/1719:ℝ)*(y 3) + (-5/12033:ℝ)*(y 4) + (-5/16044:ℝ)*(y 5) + (-5/20628:ℝ)*(y 6) + (-1/5157:ℝ)*(y 7) + (-1/6303:ℝ)*(y 8) + (-5/37818:ℝ)*(y 9) + (-5/44694:ℝ)*(y 10) + (-5/52143:ℝ)*(y 11) + (-1/12033:ℝ)*(y 12) + (-1/13752:ℝ)*(y 13) + (1/240:ℝ)*(g 1) + (1/240:ℝ)*(g 2) + (1/240:ℝ)*(g 3) + (1/240:ℝ)*(g 4) + (1/240:ℝ)*(g 5) + (1/240:ℝ)*(g 6) + (1/240:ℝ)*(g 7) + (1/240:ℝ)*(g 8) + (1/240:ℝ)*(g 9) + (1/240:ℝ)*(g 10) + (1/240:ℝ)*(g 11) + (1/240:ℝ)*(g 12) + (1/240:ℝ)*(g 13) + (1/240:ℝ)*(g 14)≤0:=by
    linear_combination (25/8022:ℝ)*row0 + (71/48132:ℝ)*row6 + (787/705936:ℝ)*row7 + (157/235312:ℝ)*row10 + (71/54626:ℝ)*row13 + (8473/11471460:ℝ)*row17 + (10331/11471460:ℝ)*row19 + (6583/4916340:ℝ)*row24 + (475/382382:ℝ)*row28 + (1075/1720719:ℝ)*row31 + (3859/3529680:ℝ)*row35 + (11281/22942920:ℝ)*row37 + (5301/15295280:ℝ)*row38 + (38/1720719:ℝ)*row43 + (10649/10324314:ℝ)*row45 + (6491/19665360:ℝ)*row50 + (383563/412972560:ℝ)*row52 + (1739/1042860:ℝ)*row56 + (1511/1042860:ℝ)*row57 + (5347/6118112:ℝ)*row64 + (41159/55063008:ℝ)*row66 + (2537/2294292:ℝ)*row71 + (659/983268:ℝ)*row73 + (547/417144:ℝ)*row78 + (251/417144:ℝ)*row80 + (389/260715:ℝ)*row85 + (121/223470:ℝ)*row87 + (353/213920:ℝ)*row92 + (941/1925280:ℝ)*row94 + (1/240:ℝ)*row97 + (1/240:ℝ)*row99 + (1/240:ℝ)*row101 + (3/1528:ℝ)*row102 + (101/45840:ℝ)*row103 + (1/240:ℝ)*row104 + (1/240:ℝ)*row106 + (1/240:ℝ)*row108 + (1/240:ℝ)*row110 + (1/240:ℝ)*row112 + (1/240:ℝ)*row114 + (1/240:ℝ)*row116 + (1/240:ℝ)*row118 + (1/240:ℝ)*row120 + (1/240:ℝ)*row122

/-- Same sharp bound from subset-cardinality averages. -/
theorem average_exact_active_14_sorted {F:ℝ→ℝ}{c:Fin 14→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 14)),(c i:ℝ)≤B)
    (act:∀ i:Fin 14, B≤F (c i))(sorted:Antitone c):
    563*M.RB univ≤573*M.HB univ:=by
  let x:Fin 14→ℝ:=fun i=>deficit F B (c i)
  let y:Fin 14→ℝ:=fun i=>surplus F B (c i)
  let g:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetG M)
  let v:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetV M)
  have v0:v 0=0:=by
    simp [v,subsetAvg_zero,subsetV_empty M muB]
  have enum:(univ:Finset (Fin 14))=({0,1,2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14)):=by decide
  have w1:subsetAvg (univ:Finset (Fin 14)) 1 (fun T=>F (top c T)-B)=(1/14:ℝ)*(y 0) + (1/14:ℝ)*(y 1) + (1/14:ℝ)*(y 2) + (1/14:ℝ)*(y 3) + (1/14:ℝ)*(y 4) + (1/14:ℝ)*(y 5) + (1/14:ℝ)*(y 6) + (1/14:ℝ)*(y 7) + (1/14:ℝ)*(y 8) + (1/14:ℝ)*(y 9) + (1/14:ℝ)*(y 10) + (1/14:ℝ)*(y 11) + (1/14:ℝ)*(y 12) + (1/14:ℝ)*(y 13):=by
    rw [averaged_rank_max c sorted F B 0]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 14)∉({1,2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (1:Fin 14)∉({2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (2:Fin 14)∉({3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (3:Fin 14)∉({4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (4:Fin 14)∉({5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (5:Fin 14)∉({6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (6:Fin 14)∉({7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (7:Fin 14)∉({8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (8:Fin 14)∉({9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (9:Fin 14)∉({10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (10:Fin 14)∉({11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (11:Fin 14)∉({12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (12:Fin 14)∉({13}:Finset (Fin 14))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v1:v 1=(1/14:ℝ)*(y 0) + (1/14:ℝ)*(y 1) + (1/14:ℝ)*(y 2) + (1/14:ℝ)*(y 3) + (1/14:ℝ)*(y 4) + (1/14:ℝ)*(y 5) + (1/14:ℝ)*(y 6) + (1/14:ℝ)*(y 7) + (1/14:ℝ)*(y 8) + (1/14:ℝ)*(y 9) + (1/14:ℝ)*(y 10) + (1/14:ℝ)*(y 11) + (1/14:ℝ)*(y 12) + (1/14:ℝ)*(y 13):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 0 (by simp)
    change v 1=subsetAvg univ 1 (fun T=>F (top c T)-B)+v 0 at H
    linarith only [H,w1,v0]
  have w2:subsetAvg (univ:Finset (Fin 14)) 2 (fun T=>F (top c T)-B)=(1/7:ℝ)*(y 0) + (12/91:ℝ)*(y 1) + (11/91:ℝ)*(y 2) + (10/91:ℝ)*(y 3) + (9/91:ℝ)*(y 4) + (8/91:ℝ)*(y 5) + (1/13:ℝ)*(y 6) + (6/91:ℝ)*(y 7) + (5/91:ℝ)*(y 8) + (4/91:ℝ)*(y 9) + (3/91:ℝ)*(y 10) + (2/91:ℝ)*(y 11) + (1/91:ℝ)*(y 12):=by
    rw [averaged_rank_max c sorted F B 1]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 14)∉({1,2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (1:Fin 14)∉({2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (2:Fin 14)∉({3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (3:Fin 14)∉({4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (4:Fin 14)∉({5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (5:Fin 14)∉({6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (6:Fin 14)∉({7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (7:Fin 14)∉({8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (8:Fin 14)∉({9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (9:Fin 14)∉({10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (10:Fin 14)∉({11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (11:Fin 14)∉({12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (12:Fin 14)∉({13}:Finset (Fin 14))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v2:v 2=(3/14:ℝ)*(y 0) + (37/182:ℝ)*(y 1) + (5/26:ℝ)*(y 2) + (33/182:ℝ)*(y 3) + (31/182:ℝ)*(y 4) + (29/182:ℝ)*(y 5) + (27/182:ℝ)*(y 6) + (25/182:ℝ)*(y 7) + (23/182:ℝ)*(y 8) + (3/26:ℝ)*(y 9) + (19/182:ℝ)*(y 10) + (17/182:ℝ)*(y 11) + (15/182:ℝ)*(y 12) + (1/14:ℝ)*(y 13):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 1 (by simp)
    change v 2=subsetAvg univ 2 (fun T=>F (top c T)-B)+v 1 at H
    linarith only [H,w2,v1]
  have w3:subsetAvg (univ:Finset (Fin 14)) 3 (fun T=>F (top c T)-B)=(3/14:ℝ)*(y 0) + (33/182:ℝ)*(y 1) + (55/364:ℝ)*(y 2) + (45/364:ℝ)*(y 3) + (9/91:ℝ)*(y 4) + (1/13:ℝ)*(y 5) + (3/52:ℝ)*(y 6) + (15/364:ℝ)*(y 7) + (5/182:ℝ)*(y 8) + (3/182:ℝ)*(y 9) + (3/364:ℝ)*(y 10) + (1/364:ℝ)*(y 11):=by
    rw [averaged_rank_max c sorted F B 2]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 14)∉({1,2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (1:Fin 14)∉({2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (2:Fin 14)∉({3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (3:Fin 14)∉({4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (4:Fin 14)∉({5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (5:Fin 14)∉({6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (6:Fin 14)∉({7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (7:Fin 14)∉({8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (8:Fin 14)∉({9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (9:Fin 14)∉({10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (10:Fin 14)∉({11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (11:Fin 14)∉({12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (12:Fin 14)∉({13}:Finset (Fin 14))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v3:v 3=(3/7:ℝ)*(y 0) + (5/13:ℝ)*(y 1) + (125/364:ℝ)*(y 2) + (111/364:ℝ)*(y 3) + (7/26:ℝ)*(y 4) + (43/182:ℝ)*(y 5) + (75/364:ℝ)*(y 6) + (5/28:ℝ)*(y 7) + (2/13:ℝ)*(y 8) + (12/91:ℝ)*(y 9) + (41/364:ℝ)*(y 10) + (5/52:ℝ)*(y 11) + (15/182:ℝ)*(y 12) + (1/14:ℝ)*(y 13):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 2 (by simp)
    change v 3=subsetAvg univ 3 (fun T=>F (top c T)-B)+v 2 at H
    linarith only [H,w3,v2]
  have w4:subsetAvg (univ:Finset (Fin 14)) 4 (fun T=>F (top c T)-B)=(2/7:ℝ)*(y 0) + (20/91:ℝ)*(y 1) + (15/91:ℝ)*(y 2) + (120/1001:ℝ)*(y 3) + (12/143:ℝ)*(y 4) + (8/143:ℝ)*(y 5) + (5/143:ℝ)*(y 6) + (20/1001:ℝ)*(y 7) + (10/1001:ℝ)*(y 8) + (4/1001:ℝ)*(y 9) + (1/1001:ℝ)*(y 10):=by
    rw [averaged_rank_max c sorted F B 3]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 14)∉({1,2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (1:Fin 14)∉({2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (2:Fin 14)∉({3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (3:Fin 14)∉({4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (4:Fin 14)∉({5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (5:Fin 14)∉({6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (6:Fin 14)∉({7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (7:Fin 14)∉({8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (8:Fin 14)∉({9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (9:Fin 14)∉({10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (10:Fin 14)∉({11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (11:Fin 14)∉({12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (12:Fin 14)∉({13}:Finset (Fin 14))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v4:v 4=(5/7:ℝ)*(y 0) + (55/91:ℝ)*(y 1) + (185/364:ℝ)*(y 2) + (243/572:ℝ)*(y 3) + (101/286:ℝ)*(y 4) + (45/154:ℝ)*(y 5) + (965/4004:ℝ)*(y 6) + (795/4004:ℝ)*(y 7) + (164/1001:ℝ)*(y 8) + (136/1001:ℝ)*(y 9) + (5/44:ℝ)*(y 10) + (5/52:ℝ)*(y 11) + (15/182:ℝ)*(y 12) + (1/14:ℝ)*(y 13):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 3 (by simp)
    change v 4=subsetAvg univ 4 (fun T=>F (top c T)-B)+v 3 at H
    linarith only [H,w4,v3]
  have w5:subsetAvg (univ:Finset (Fin 14)) 5 (fun T=>F (top c T)-B)=(5/14:ℝ)*(y 0) + (45/182:ℝ)*(y 1) + (15/91:ℝ)*(y 2) + (15/143:ℝ)*(y 3) + (9/143:ℝ)*(y 4) + (5/143:ℝ)*(y 5) + (5/286:ℝ)*(y 6) + (15/2002:ℝ)*(y 7) + (5/2002:ℝ)*(y 8) + (1/2002:ℝ)*(y 9):=by
    rw [averaged_rank_max c sorted F B 4]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 14)∉({1,2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (1:Fin 14)∉({2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (2:Fin 14)∉({3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (3:Fin 14)∉({4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (4:Fin 14)∉({5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (5:Fin 14)∉({6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (6:Fin 14)∉({7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (7:Fin 14)∉({8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (8:Fin 14)∉({9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (9:Fin 14)∉({10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (10:Fin 14)∉({11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (11:Fin 14)∉({12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (12:Fin 14)∉({13}:Finset (Fin 14))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v5:v 5=(15/14:ℝ)*(y 0) + (155/182:ℝ)*(y 1) + (35/52:ℝ)*(y 2) + (303/572:ℝ)*(y 3) + (119/286:ℝ)*(y 4) + (655/2002:ℝ)*(y 5) + (1035/4004:ℝ)*(y 6) + (75/364:ℝ)*(y 7) + (333/2002:ℝ)*(y 8) + (3/22:ℝ)*(y 9) + (5/44:ℝ)*(y 10) + (5/52:ℝ)*(y 11) + (15/182:ℝ)*(y 12) + (1/14:ℝ)*(y 13):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 4 (by simp)
    change v 5=subsetAvg univ 5 (fun T=>F (top c T)-B)+v 4 at H
    linarith only [H,w5,v4]
  have w6:subsetAvg (univ:Finset (Fin 14)) 6 (fun T=>F (top c T)-B)=(3/7:ℝ)*(y 0) + (24/91:ℝ)*(y 1) + (2/13:ℝ)*(y 2) + (12/143:ℝ)*(y 3) + (6/143:ℝ)*(y 4) + (8/429:ℝ)*(y 5) + (1/143:ℝ)*(y 6) + (2/1001:ℝ)*(y 7) + (1/3003:ℝ)*(y 8):=by
    rw [averaged_rank_max c sorted F B 5]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 14)∉({1,2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (1:Fin 14)∉({2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (2:Fin 14)∉({3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (3:Fin 14)∉({4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (4:Fin 14)∉({5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (5:Fin 14)∉({6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (6:Fin 14)∉({7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (7:Fin 14)∉({8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (8:Fin 14)∉({9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (9:Fin 14)∉({10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (10:Fin 14)∉({11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (11:Fin 14)∉({12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (12:Fin 14)∉({13}:Finset (Fin 14))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v6:v 6=(3/2:ℝ)*(y 0) + (29/26:ℝ)*(y 1) + (43/52:ℝ)*(y 2) + (27/44:ℝ)*(y 3) + (131/286:ℝ)*(y 4) + (2077/6006:ℝ)*(y 5) + (1063/4004:ℝ)*(y 6) + (119/572:ℝ)*(y 7) + (1/6:ℝ)*(y 8) + (3/22:ℝ)*(y 9) + (5/44:ℝ)*(y 10) + (5/52:ℝ)*(y 11) + (15/182:ℝ)*(y 12) + (1/14:ℝ)*(y 13):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 5 (by simp)
    change v 6=subsetAvg univ 6 (fun T=>F (top c T)-B)+v 5 at H
    linarith only [H,w6,v5]
  have w7:subsetAvg (univ:Finset (Fin 14)) 7 (fun T=>F (top c T)-B)=(1/2:ℝ)*(y 0) + (7/26:ℝ)*(y 1) + (7/52:ℝ)*(y 2) + (35/572:ℝ)*(y 3) + (7/286:ℝ)*(y 4) + (7/858:ℝ)*(y 5) + (7/3432:ℝ)*(y 6) + (1/3432:ℝ)*(y 7):=by
    rw [averaged_rank_max c sorted F B 6]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 14)∉({1,2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (1:Fin 14)∉({2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (2:Fin 14)∉({3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (3:Fin 14)∉({4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (4:Fin 14)∉({5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (5:Fin 14)∉({6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (6:Fin 14)∉({7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (7:Fin 14)∉({8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (8:Fin 14)∉({9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (9:Fin 14)∉({10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (10:Fin 14)∉({11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (11:Fin 14)∉({12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (12:Fin 14)∉({13}:Finset (Fin 14))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v7:v 7=2*(y 0) + (18/13:ℝ)*(y 1) + (25/26:ℝ)*(y 2) + (193/286:ℝ)*(y 3) + (69/143:ℝ)*(y 4) + (1063/3003:ℝ)*(y 5) + (6427/24024:ℝ)*(y 6) + (5/24:ℝ)*(y 7) + (1/6:ℝ)*(y 8) + (3/22:ℝ)*(y 9) + (5/44:ℝ)*(y 10) + (5/52:ℝ)*(y 11) + (15/182:ℝ)*(y 12) + (1/14:ℝ)*(y 13):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 6 (by simp)
    change v 7=subsetAvg univ 7 (fun T=>F (top c T)-B)+v 6 at H
    linarith only [H,w7,v6]
  have w8:subsetAvg (univ:Finset (Fin 14)) 8 (fun T=>F (top c T)-B)=(4/7:ℝ)*(y 0) + (24/91:ℝ)*(y 1) + (10/91:ℝ)*(y 2) + (40/1001:ℝ)*(y 3) + (12/1001:ℝ)*(y 4) + (8/3003:ℝ)*(y 5) + (1/3003:ℝ)*(y 6):=by
    rw [averaged_rank_max c sorted F B 7]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 14)∉({1,2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (1:Fin 14)∉({2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (2:Fin 14)∉({3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (3:Fin 14)∉({4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (4:Fin 14)∉({5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (5:Fin 14)∉({6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (6:Fin 14)∉({7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (7:Fin 14)∉({8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (8:Fin 14)∉({9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (9:Fin 14)∉({10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (10:Fin 14)∉({11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (11:Fin 14)∉({12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (12:Fin 14)∉({13}:Finset (Fin 14))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v8:v 8=(18/7:ℝ)*(y 0) + (150/91:ℝ)*(y 1) + (15/14:ℝ)*(y 2) + (1431/2002:ℝ)*(y 3) + (45/91:ℝ)*(y 4) + (51/143:ℝ)*(y 5) + (15/56:ℝ)*(y 6) + (5/24:ℝ)*(y 7) + (1/6:ℝ)*(y 8) + (3/22:ℝ)*(y 9) + (5/44:ℝ)*(y 10) + (5/52:ℝ)*(y 11) + (15/182:ℝ)*(y 12) + (1/14:ℝ)*(y 13):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 7 (by simp)
    change v 8=subsetAvg univ 8 (fun T=>F (top c T)-B)+v 7 at H
    linarith only [H,w8,v7]
  have w9:subsetAvg (univ:Finset (Fin 14)) 9 (fun T=>F (top c T)-B)=(9/14:ℝ)*(y 0) + (45/182:ℝ)*(y 1) + (15/182:ℝ)*(y 2) + (45/2002:ℝ)*(y 3) + (9/2002:ℝ)*(y 4) + (1/2002:ℝ)*(y 5):=by
    rw [averaged_rank_max c sorted F B 8]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 14)∉({1,2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (1:Fin 14)∉({2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (2:Fin 14)∉({3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (3:Fin 14)∉({4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (4:Fin 14)∉({5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (5:Fin 14)∉({6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (6:Fin 14)∉({7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (7:Fin 14)∉({8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (8:Fin 14)∉({9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (9:Fin 14)∉({10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (10:Fin 14)∉({11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (11:Fin 14)∉({12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (12:Fin 14)∉({13}:Finset (Fin 14))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v9:v 9=(45/14:ℝ)*(y 0) + (345/182:ℝ)*(y 1) + (15/13:ℝ)*(y 2) + (738/1001:ℝ)*(y 3) + (999/2002:ℝ)*(y 4) + (5/14:ℝ)*(y 5) + (15/56:ℝ)*(y 6) + (5/24:ℝ)*(y 7) + (1/6:ℝ)*(y 8) + (3/22:ℝ)*(y 9) + (5/44:ℝ)*(y 10) + (5/52:ℝ)*(y 11) + (15/182:ℝ)*(y 12) + (1/14:ℝ)*(y 13):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 8 (by simp)
    change v 9=subsetAvg univ 9 (fun T=>F (top c T)-B)+v 8 at H
    linarith only [H,w9,v8]
  have w10:subsetAvg (univ:Finset (Fin 14)) 10 (fun T=>F (top c T)-B)=(5/7:ℝ)*(y 0) + (20/91:ℝ)*(y 1) + (5/91:ℝ)*(y 2) + (10/1001:ℝ)*(y 3) + (1/1001:ℝ)*(y 4):=by
    rw [averaged_rank_max c sorted F B 9]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 14)∉({1,2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (1:Fin 14)∉({2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (2:Fin 14)∉({3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (3:Fin 14)∉({4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (4:Fin 14)∉({5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (5:Fin 14)∉({6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (6:Fin 14)∉({7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (7:Fin 14)∉({8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (8:Fin 14)∉({9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (9:Fin 14)∉({10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (10:Fin 14)∉({11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (11:Fin 14)∉({12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (12:Fin 14)∉({13}:Finset (Fin 14))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v10:v 10=(55/14:ℝ)*(y 0) + (55/26:ℝ)*(y 1) + (110/91:ℝ)*(y 2) + (68/91:ℝ)*(y 3) + (1/2:ℝ)*(y 4) + (5/14:ℝ)*(y 5) + (15/56:ℝ)*(y 6) + (5/24:ℝ)*(y 7) + (1/6:ℝ)*(y 8) + (3/22:ℝ)*(y 9) + (5/44:ℝ)*(y 10) + (5/52:ℝ)*(y 11) + (15/182:ℝ)*(y 12) + (1/14:ℝ)*(y 13):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 9 (by simp)
    change v 10=subsetAvg univ 10 (fun T=>F (top c T)-B)+v 9 at H
    linarith only [H,w10,v9]
  have w11:subsetAvg (univ:Finset (Fin 14)) 11 (fun T=>F (top c T)-B)=(11/14:ℝ)*(y 0) + (33/182:ℝ)*(y 1) + (11/364:ℝ)*(y 2) + (1/364:ℝ)*(y 3):=by
    rw [averaged_rank_max c sorted F B 10]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 14)∉({1,2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (1:Fin 14)∉({2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (2:Fin 14)∉({3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (3:Fin 14)∉({4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (4:Fin 14)∉({5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (5:Fin 14)∉({6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (6:Fin 14)∉({7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (7:Fin 14)∉({8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (8:Fin 14)∉({9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (9:Fin 14)∉({10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (10:Fin 14)∉({11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (11:Fin 14)∉({12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (12:Fin 14)∉({13}:Finset (Fin 14))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v11:v 11=(33/7:ℝ)*(y 0) + (209/91:ℝ)*(y 1) + (451/364:ℝ)*(y 2) + (3/4:ℝ)*(y 3) + (1/2:ℝ)*(y 4) + (5/14:ℝ)*(y 5) + (15/56:ℝ)*(y 6) + (5/24:ℝ)*(y 7) + (1/6:ℝ)*(y 8) + (3/22:ℝ)*(y 9) + (5/44:ℝ)*(y 10) + (5/52:ℝ)*(y 11) + (15/182:ℝ)*(y 12) + (1/14:ℝ)*(y 13):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 10 (by simp)
    change v 11=subsetAvg univ 11 (fun T=>F (top c T)-B)+v 10 at H
    linarith only [H,w11,v10]
  have w12:subsetAvg (univ:Finset (Fin 14)) 12 (fun T=>F (top c T)-B)=(6/7:ℝ)*(y 0) + (12/91:ℝ)*(y 1) + (1/91:ℝ)*(y 2):=by
    rw [averaged_rank_max c sorted F B 11]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 14)∉({1,2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (1:Fin 14)∉({2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (2:Fin 14)∉({3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (3:Fin 14)∉({4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (4:Fin 14)∉({5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (5:Fin 14)∉({6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (6:Fin 14)∉({7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (7:Fin 14)∉({8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (8:Fin 14)∉({9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (9:Fin 14)∉({10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (10:Fin 14)∉({11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (11:Fin 14)∉({12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (12:Fin 14)∉({13}:Finset (Fin 14))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v12:v 12=(39/7:ℝ)*(y 0) + (17/7:ℝ)*(y 1) + (5/4:ℝ)*(y 2) + (3/4:ℝ)*(y 3) + (1/2:ℝ)*(y 4) + (5/14:ℝ)*(y 5) + (15/56:ℝ)*(y 6) + (5/24:ℝ)*(y 7) + (1/6:ℝ)*(y 8) + (3/22:ℝ)*(y 9) + (5/44:ℝ)*(y 10) + (5/52:ℝ)*(y 11) + (15/182:ℝ)*(y 12) + (1/14:ℝ)*(y 13):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 11 (by simp)
    change v 12=subsetAvg univ 12 (fun T=>F (top c T)-B)+v 11 at H
    linarith only [H,w12,v11]
  have w13:subsetAvg (univ:Finset (Fin 14)) 13 (fun T=>F (top c T)-B)=(13/14:ℝ)*(y 0) + (1/14:ℝ)*(y 1):=by
    rw [averaged_rank_max c sorted F B 12]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 14)∉({1,2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (1:Fin 14)∉({2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (2:Fin 14)∉({3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (3:Fin 14)∉({4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (4:Fin 14)∉({5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (5:Fin 14)∉({6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (6:Fin 14)∉({7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (7:Fin 14)∉({8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (8:Fin 14)∉({9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (9:Fin 14)∉({10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (10:Fin 14)∉({11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (11:Fin 14)∉({12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (12:Fin 14)∉({13}:Finset (Fin 14))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v13:v 13=(13/2:ℝ)*(y 0) + (5/2:ℝ)*(y 1) + (5/4:ℝ)*(y 2) + (3/4:ℝ)*(y 3) + (1/2:ℝ)*(y 4) + (5/14:ℝ)*(y 5) + (15/56:ℝ)*(y 6) + (5/24:ℝ)*(y 7) + (1/6:ℝ)*(y 8) + (3/22:ℝ)*(y 9) + (5/44:ℝ)*(y 10) + (5/52:ℝ)*(y 11) + (15/182:ℝ)*(y 12) + (1/14:ℝ)*(y 13):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 12 (by simp)
    change v 13=subsetAvg univ 13 (fun T=>F (top c T)-B)+v 12 at H
    linarith only [H,w13,v12]
  have w14:subsetAvg (univ:Finset (Fin 14)) 14 (fun T=>F (top c T)-B)=(y 0):=by
    rw [averaged_rank_max c sorted F B 13]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 14)∉({1,2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (1:Fin 14)∉({2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (2:Fin 14)∉({3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (3:Fin 14)∉({4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (4:Fin 14)∉({5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (5:Fin 14)∉({6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (6:Fin 14)∉({7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (7:Fin 14)∉({8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (8:Fin 14)∉({9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (9:Fin 14)∉({10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (10:Fin 14)∉({11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (11:Fin 14)∉({12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (12:Fin 14)∉({13}:Finset (Fin 14))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v14:v 14=(15/2:ℝ)*(y 0) + (5/2:ℝ)*(y 1) + (5/4:ℝ)*(y 2) + (3/4:ℝ)*(y 3) + (1/2:ℝ)*(y 4) + (5/14:ℝ)*(y 5) + (15/56:ℝ)*(y 6) + (5/24:ℝ)*(y 7) + (1/6:ℝ)*(y 8) + (3/22:ℝ)*(y 9) + (5/44:ℝ)*(y 10) + (5/52:ℝ)*(y 11) + (15/182:ℝ)*(y 12) + (1/14:ℝ)*(y 13):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 13 (by simp)
    change v 14=subsetAvg univ 14 (fun T=>F (top c T)-B)+v 13 at H
    linarith only [H,w14,v13]
  have row0:-1*(F 0) + (x 0) + (y 0)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 0))]
  have row6:-1*(y 0) + (y 1)≤0:=by
    have Q:(c 1:ℝ)≤c 0:=by exact_mod_cast sorted (by decide : (0:Fin 14)≤1)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row7:-1*(F 0) + (x 1) + (y 1)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 1))]
  have row10:-1*(F B) + 3*(x 1) + 2*(y 1)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 1)) (bounds 1 (mem_univ _)) muB (act 1)).2.2.2]
  have row13:-1*(y 1) + (y 2)≤0:=by
    have Q:(c 2:ℝ)≤c 1:=by exact_mod_cast sorted (by decide : (1:Fin 14)≤2)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row17:-1*(F B) + 3*(x 2) + 2*(y 2)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 2)) (bounds 2 (mem_univ _)) muB (act 2)).2.2.2]
  have row19:(x 2) + -1*(x 3)≤0:=by
    have Q:(c 3:ℝ)≤c 2:=by exact_mod_cast sorted (by decide : (2:Fin 14)≤3)
    dsimp [x,deficit]
    linarith only [max_le_max_right (F 0) Q]
  have row24:-1*(F B) + 3*(x 3) + 2*(y 3)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 3)) (bounds 3 (mem_univ _)) muB (act 3)).2.2.2]
  have row28:-1*(F 0) + (x 4) + (y 4)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 4))]
  have row31:-1*(F B) + 3*(x 4) + 2*(y 4)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 4)) (bounds 4 (mem_univ _)) muB (act 4)).2.2.2]
  have row35:-1*(F 0) + (x 5) + (y 5)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 5))]
  have row37:-1*B + 2*(x 5) + (y 5)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 5)) (bounds 5 (mem_univ _)) muB (act 5)).2.2.1]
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
  have row56:-1*(F 0) + (x 8) + (y 8)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 8))]
  have row57:-1*B + (F 0) + (x 8)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 8:ℝ)]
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
  have avgX:xAvg F B c univ=(1/14:ℝ)*(x 0) + (1/14:ℝ)*(x 1) + (1/14:ℝ)*(x 2) + (1/14:ℝ)*(x 3) + (1/14:ℝ)*(x 4) + (1/14:ℝ)*(x 5) + (1/14:ℝ)*(x 6) + (1/14:ℝ)*(x 7) + (1/14:ℝ)*(x 8) + (1/14:ℝ)*(x 9) + (1/14:ℝ)*(x 10) + (1/14:ℝ)*(x 11) + (1/14:ℝ)*(x 12) + (1/14:ℝ)*(x 13):=by
    unfold xAvg average
    simp only [card_univ,Fintype.card_fin]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 14)∉({1,2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (1:Fin 14)∉({2,3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (2:Fin 14)∉({3,4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (3:Fin 14)∉({4,5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (4:Fin 14)∉({5,6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (5:Fin 14)∉({6,7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (6:Fin 14)∉({7,8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (7:Fin 14)∉({8,9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (8:Fin 14)∉({9,10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (9:Fin 14)∉({10,11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (10:Fin 14)∉({11,12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (11:Fin 14)∉({12,13}:Finset (Fin 14))),Finset.sum_insert (by decide : (12:Fin 14)∉({13}:Finset (Fin 14))),Finset.sum_singleton]
    norm_num [x] <;> ring
  have row97:(-1/14:ℝ)*(y 0) + (-1/14:ℝ)*(y 1) + (-1/14:ℝ)*(y 2) + (-1/14:ℝ)*(y 3) + (-1/14:ℝ)*(y 4) + (-1/14:ℝ)*(y 5) + (-1/14:ℝ)*(y 6) + (-1/14:ℝ)*(y 7) + (-1/14:ℝ)*(y 8) + (-1/14:ℝ)*(y 9) + (-1/14:ℝ)*(y 10) + (-1/14:ℝ)*(y 11) + (-1/14:ℝ)*(y 12) + (-1/14:ℝ)*(y 13) + (g 1)≤0:=by
    have A:=averaged_G_le_V M 1
    change g 1≤v 1 at A
    rw [v1] at A
    linarith only [A]
  have row99:(-3/14:ℝ)*(y 0) + (-37/182:ℝ)*(y 1) + (-5/26:ℝ)*(y 2) + (-33/182:ℝ)*(y 3) + (-31/182:ℝ)*(y 4) + (-29/182:ℝ)*(y 5) + (-27/182:ℝ)*(y 6) + (-25/182:ℝ)*(y 7) + (-23/182:ℝ)*(y 8) + (-3/26:ℝ)*(y 9) + (-19/182:ℝ)*(y 10) + (-17/182:ℝ)*(y 11) + (-15/182:ℝ)*(y 12) + (-1/14:ℝ)*(y 13) + (g 2)≤0:=by
    have A:=averaged_G_le_V M 2
    change g 2≤v 2 at A
    rw [v2] at A
    linarith only [A]
  have row101:(-3/7:ℝ)*(y 0) + (-5/13:ℝ)*(y 1) + (-125/364:ℝ)*(y 2) + (-111/364:ℝ)*(y 3) + (-7/26:ℝ)*(y 4) + (-43/182:ℝ)*(y 5) + (-75/364:ℝ)*(y 6) + (-5/28:ℝ)*(y 7) + (-2/13:ℝ)*(y 8) + (-12/91:ℝ)*(y 9) + (-41/364:ℝ)*(y 10) + (-5/52:ℝ)*(y 11) + (-15/182:ℝ)*(y 12) + (-1/14:ℝ)*(y 13) + (g 3)≤0:=by
    have A:=averaged_G_le_V M 3
    change g 3≤v 3 at A
    rw [v3] at A
    linarith only [A]
  have row102:(-1/14:ℝ)*(x 0) + (-1/14:ℝ)*(x 1) + (-1/14:ℝ)*(x 2) + (-1/14:ℝ)*(x 3) + (-1/14:ℝ)*(x 4) + (-1/14:ℝ)*(x 5) + (-1/14:ℝ)*(x 6) + (-1/14:ℝ)*(x 7) + (-1/14:ℝ)*(x 8) + (-1/14:ℝ)*(x 9) + (-1/14:ℝ)*(x 10) + (-1/14:ℝ)*(x 11) + (-1/14:ℝ)*(x 12) + (-1/14:ℝ)*(x 13) + (g 4)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 4 (by decide) (by simp)
    change g 4≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row103:(-5/7:ℝ)*(y 0) + (-55/91:ℝ)*(y 1) + (-185/364:ℝ)*(y 2) + (-243/572:ℝ)*(y 3) + (-101/286:ℝ)*(y 4) + (-45/154:ℝ)*(y 5) + (-965/4004:ℝ)*(y 6) + (-795/4004:ℝ)*(y 7) + (-164/1001:ℝ)*(y 8) + (-136/1001:ℝ)*(y 9) + (-5/44:ℝ)*(y 10) + (-5/52:ℝ)*(y 11) + (-15/182:ℝ)*(y 12) + (-1/14:ℝ)*(y 13) + (g 4)≤0:=by
    have A:=averaged_G_le_V M 4
    change g 4≤v 4 at A
    rw [v4] at A
    linarith only [A]
  have row104:(-1/14:ℝ)*(x 0) + (-1/14:ℝ)*(x 1) + (-1/14:ℝ)*(x 2) + (-1/14:ℝ)*(x 3) + (-1/14:ℝ)*(x 4) + (-1/14:ℝ)*(x 5) + (-1/14:ℝ)*(x 6) + (-1/14:ℝ)*(x 7) + (-1/14:ℝ)*(x 8) + (-1/14:ℝ)*(x 9) + (-1/14:ℝ)*(x 10) + (-1/14:ℝ)*(x 11) + (-1/14:ℝ)*(x 12) + (-1/14:ℝ)*(x 13) + (g 5)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 5 (by decide) (by simp)
    change g 5≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row106:(-1/14:ℝ)*(x 0) + (-1/14:ℝ)*(x 1) + (-1/14:ℝ)*(x 2) + (-1/14:ℝ)*(x 3) + (-1/14:ℝ)*(x 4) + (-1/14:ℝ)*(x 5) + (-1/14:ℝ)*(x 6) + (-1/14:ℝ)*(x 7) + (-1/14:ℝ)*(x 8) + (-1/14:ℝ)*(x 9) + (-1/14:ℝ)*(x 10) + (-1/14:ℝ)*(x 11) + (-1/14:ℝ)*(x 12) + (-1/14:ℝ)*(x 13) + (g 6)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 6 (by decide) (by simp)
    change g 6≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row108:(-1/14:ℝ)*(x 0) + (-1/14:ℝ)*(x 1) + (-1/14:ℝ)*(x 2) + (-1/14:ℝ)*(x 3) + (-1/14:ℝ)*(x 4) + (-1/14:ℝ)*(x 5) + (-1/14:ℝ)*(x 6) + (-1/14:ℝ)*(x 7) + (-1/14:ℝ)*(x 8) + (-1/14:ℝ)*(x 9) + (-1/14:ℝ)*(x 10) + (-1/14:ℝ)*(x 11) + (-1/14:ℝ)*(x 12) + (-1/14:ℝ)*(x 13) + (g 7)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 7 (by decide) (by simp)
    change g 7≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row110:(-1/14:ℝ)*(x 0) + (-1/14:ℝ)*(x 1) + (-1/14:ℝ)*(x 2) + (-1/14:ℝ)*(x 3) + (-1/14:ℝ)*(x 4) + (-1/14:ℝ)*(x 5) + (-1/14:ℝ)*(x 6) + (-1/14:ℝ)*(x 7) + (-1/14:ℝ)*(x 8) + (-1/14:ℝ)*(x 9) + (-1/14:ℝ)*(x 10) + (-1/14:ℝ)*(x 11) + (-1/14:ℝ)*(x 12) + (-1/14:ℝ)*(x 13) + (g 8)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 8 (by decide) (by simp)
    change g 8≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row112:(-1/14:ℝ)*(x 0) + (-1/14:ℝ)*(x 1) + (-1/14:ℝ)*(x 2) + (-1/14:ℝ)*(x 3) + (-1/14:ℝ)*(x 4) + (-1/14:ℝ)*(x 5) + (-1/14:ℝ)*(x 6) + (-1/14:ℝ)*(x 7) + (-1/14:ℝ)*(x 8) + (-1/14:ℝ)*(x 9) + (-1/14:ℝ)*(x 10) + (-1/14:ℝ)*(x 11) + (-1/14:ℝ)*(x 12) + (-1/14:ℝ)*(x 13) + (g 9)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 9 (by decide) (by simp)
    change g 9≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row114:(-1/14:ℝ)*(x 0) + (-1/14:ℝ)*(x 1) + (-1/14:ℝ)*(x 2) + (-1/14:ℝ)*(x 3) + (-1/14:ℝ)*(x 4) + (-1/14:ℝ)*(x 5) + (-1/14:ℝ)*(x 6) + (-1/14:ℝ)*(x 7) + (-1/14:ℝ)*(x 8) + (-1/14:ℝ)*(x 9) + (-1/14:ℝ)*(x 10) + (-1/14:ℝ)*(x 11) + (-1/14:ℝ)*(x 12) + (-1/14:ℝ)*(x 13) + (g 10)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 10 (by decide) (by simp)
    change g 10≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row116:(-1/14:ℝ)*(x 0) + (-1/14:ℝ)*(x 1) + (-1/14:ℝ)*(x 2) + (-1/14:ℝ)*(x 3) + (-1/14:ℝ)*(x 4) + (-1/14:ℝ)*(x 5) + (-1/14:ℝ)*(x 6) + (-1/14:ℝ)*(x 7) + (-1/14:ℝ)*(x 8) + (-1/14:ℝ)*(x 9) + (-1/14:ℝ)*(x 10) + (-1/14:ℝ)*(x 11) + (-1/14:ℝ)*(x 12) + (-1/14:ℝ)*(x 13) + (g 11)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 11 (by decide) (by simp)
    change g 11≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row118:(-1/14:ℝ)*(x 0) + (-1/14:ℝ)*(x 1) + (-1/14:ℝ)*(x 2) + (-1/14:ℝ)*(x 3) + (-1/14:ℝ)*(x 4) + (-1/14:ℝ)*(x 5) + (-1/14:ℝ)*(x 6) + (-1/14:ℝ)*(x 7) + (-1/14:ℝ)*(x 8) + (-1/14:ℝ)*(x 9) + (-1/14:ℝ)*(x 10) + (-1/14:ℝ)*(x 11) + (-1/14:ℝ)*(x 12) + (-1/14:ℝ)*(x 13) + (g 12)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 12 (by decide) (by simp)
    change g 12≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row120:(-1/14:ℝ)*(x 0) + (-1/14:ℝ)*(x 1) + (-1/14:ℝ)*(x 2) + (-1/14:ℝ)*(x 3) + (-1/14:ℝ)*(x 4) + (-1/14:ℝ)*(x 5) + (-1/14:ℝ)*(x 6) + (-1/14:ℝ)*(x 7) + (-1/14:ℝ)*(x 8) + (-1/14:ℝ)*(x 9) + (-1/14:ℝ)*(x 10) + (-1/14:ℝ)*(x 11) + (-1/14:ℝ)*(x 12) + (-1/14:ℝ)*(x 13) + (g 13)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 13 (by decide) (by simp)
    change g 13≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row122:(-1/14:ℝ)*(x 0) + (-1/14:ℝ)*(x 1) + (-1/14:ℝ)*(x 2) + (-1/14:ℝ)*(x 3) + (-1/14:ℝ)*(x 4) + (-1/14:ℝ)*(x 5) + (-1/14:ℝ)*(x 6) + (-1/14:ℝ)*(x 7) + (-1/14:ℝ)*(x 8) + (-1/14:ℝ)*(x 9) + (-1/14:ℝ)*(x 10) + (-1/14:ℝ)*(x 11) + (-1/14:ℝ)*(x 12) + (-1/14:ℝ)*(x 13) + (g 14)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 14 (by decide) (by simp)
    change g 14≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have cert:=avg_active_14_dual B (F B) (F 0) x y g row0 row6 row7 row10 row13 row17 row19 row24 row28 row31 row35 row37 row38 row43 row45 row50 row52 row56 row57 row64 row66 row71 row73 row78 row80 row85 row87 row92 row94 row97 row99 row101 row102 row103 row104 row106 row108 row110 row112 row114 row116 row118 row120 row122
  have E:=averaged_E_sum M muB 14 (by simp)
  have D:=averaged_D_sum M hF muB bounds 14 (by simp)
  have eFull:subsetAvg (univ:Finset (Fin 14)) 14 (subsetE M)=subsetE M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 14)) (subsetE M)
  have dFull:subsetAvg (univ:Finset (Fin 14)) 14 (subsetD M)=subsetD M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 14)) (subsetD M)
  rw [eFull] at E
  rw [dFull] at D
  change subsetE M univ=∑ j∈range 14,v (j+1) at E
  change subsetD M univ=∑ j∈range 14,g (j+1) at D
  simp only [sum_range_succ,sum_range_zero,zero_add] at E D
  rw [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14] at E
  unfold subsetE base at E
  unfold subsetD at D
  norm_num at E D
  linarith only [E,D,cert]

#print axioms avg_active_14_dual
#print axioms average_exact_active_14_sorted
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

theorem active_14_exact_bound (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)(card:S.card=14)
    (active:∀ i∈S,B≤F (c i)):
    563*M.RB S≤573*M.HB S:=by
  obtain ⟨v,hv,sort⟩:=descending_enumeration c 14 S card
  have vu:(univ:Finset (Fin 14)).map v⊆U:=by rw [hv]; exact hs
  let Q:=restrictRecurrences M v vu
  have vb:∀ i∈(univ:Finset (Fin 14)),((c∘v) i:ℝ)≤B:=by
    intro i hi
    apply bounds (v i);apply hs
    rw [←hv];exact mem_map.mpr ⟨i,hi,rfl⟩
  have va:∀ i:Fin 14, B≤F ((c∘v) i):=by
    intro i;apply active (v i);rw [←hv];exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have H:=average_exact_active_14_sorted Q hF muB vb va sort
  change 563*M.RB (univ.map v)≤573*M.HB (univ.map v) at H
  rwa [hv] at H

theorem active_14_pruned_bound (M:Recurrences F c B U)(hF:StageShape F)
    (B0:0≤B)(bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)
    (card:(activeSet F B c S).card=14):
    563*M.RB S≤573*M.HB S:=by
  rcases le_or_gt B (F 0) with h|h
  · have E:=high_mean_full_eq M hF h bounds S hs
    have H:=B0.trans (hb_ge M hF S hs)
    linarith only [E,H]
  · have R:=rb_eq_prune M hF S hs
    have H:=hb_ge_prune M hF bounds S hs
    have A:=active_14_exact_bound M hF h.le bounds (activeSet F B c S) ((active_subset S).trans hs) card
      (fun i hi=>(active_mem S i).mp hi |>.2)
    linarith only [R,H,A]

theorem actual_integrable_14_active {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x→(c i:ℝ)≤(c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let G:=oneRandomStages F c x
    (activeSet F B c U).card=14 → 563*revealedOrder G≤573*hiddenOrder G:=by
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
  have H:=active_14_pruned_bound Q shape (NNReal.coe_nonneg _) ub U Subset.rfl card
  change 563*revTest G id (insert b (insert x U))≤573*hidSet G (insert b (insert x U)) at H
  have E:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by
    ext i; simp [U];tauto
  rw [E] at H
  change 563*revealedOrder G≤573*hiddenOrder G
  simpa [revTest,hidSet,revealedOrder,hiddenOrder] using H

#print axioms active_14_exact_bound
#print axioms active_14_pruned_bound
#print axioms actual_integrable_14_active


end
end HeterogeneousSure
end OrderValue
