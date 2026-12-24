import MathProofs.OrderValueActiveCounts.AverageActiveRecurrences
import MathProofs.OrderValueActiveCounts.SortedRecurrences
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0

/-- Rational finite-dimensional dual; abstract variables avoid
unfolding the stopping recurrences in the algebraic proof. -/
theorem avg_active_16_dual (B C μ:ℝ)(x y:Fin 16→ℝ)(g:ℕ→ℝ)
    (row1:-1*B + μ + (x 0)≤0)
    (row3:-1*C + 3*(x 0) + 2*(y 0)≤0)
    (row6:-1*(y 0) + (y 1)≤0)
    (row10:-1*C + 3*(x 1) + 2*(y 1)≤0)
    (row14:-1*μ + (x 2) + (y 2)≤0)
    (row17:-1*C + 3*(x 2) + 2*(y 2)≤0)
    (row21:-1*μ + (x 3) + (y 3)≤0)
    (row24:-1*C + 3*(x 3) + 2*(y 3)≤0)
    (row28:-1*μ + (x 4) + (y 4)≤0)
    (row31:-1*C + 3*(x 4) + 2*(y 4)≤0)
    (row35:-1*μ + (x 5) + (y 5)≤0)
    (row38:-1*C + 3*(x 5) + 2*(y 5)≤0)
    (row42:-1*μ + (x 6) + (y 6)≤0)
    (row45:-1*C + 3*(x 6) + 2*(y 6)≤0)
    (row50:-1*B + μ + (x 7)≤0)
    (row52:-1*C + 3*(x 7) + 2*(y 7)≤0)
    (row57:-1*B + μ + (x 8)≤0)
    (row59:-1*C + 3*(x 8) + 2*(y 8)≤0)
    (row65:-1*B + 2*(x 9) + (y 9)≤0)
    (row66:-1*C + 3*(x 9) + 2*(y 9)≤0)
    (row71:-1*B + μ + (x 10)≤0)
    (row73:-1*C + 3*(x 10) + 2*(y 10)≤0)
    (row78:-1*B + μ + (x 11)≤0)
    (row80:-1*C + 3*(x 11) + 2*(y 11)≤0)
    (row85:-1*B + μ + (x 12)≤0)
    (row87:-1*C + 3*(x 12) + 2*(y 12)≤0)
    (row92:-1*B + μ + (x 13)≤0)
    (row93:-1*B + 2*(x 13) + (y 13)≤0)
    (row94:-1*C + 3*(x 13) + 2*(y 13)≤0)
    (row99:-1*B + μ + (x 14)≤0)
    (row101:-1*C + 3*(x 14) + 2*(y 14)≤0)
    (row106:-1*B + μ + (x 15)≤0)
    (row108:-1*C + 3*(x 15) + 2*(y 15)≤0)
    (row111:(-1/16:ℝ)*(y 0) + (-1/16:ℝ)*(y 1) + (-1/16:ℝ)*(y 2) + (-1/16:ℝ)*(y 3) + (-1/16:ℝ)*(y 4) + (-1/16:ℝ)*(y 5) + (-1/16:ℝ)*(y 6) + (-1/16:ℝ)*(y 7) + (-1/16:ℝ)*(y 8) + (-1/16:ℝ)*(y 9) + (-1/16:ℝ)*(y 10) + (-1/16:ℝ)*(y 11) + (-1/16:ℝ)*(y 12) + (-1/16:ℝ)*(y 13) + (-1/16:ℝ)*(y 14) + (-1/16:ℝ)*(y 15) + (g 1)≤0)
    (row113:(-3/16:ℝ)*(y 0) + (-43/240:ℝ)*(y 1) + (-41/240:ℝ)*(y 2) + (-13/80:ℝ)*(y 3) + (-37/240:ℝ)*(y 4) + (-7/48:ℝ)*(y 5) + (-11/80:ℝ)*(y 6) + (-31/240:ℝ)*(y 7) + (-29/240:ℝ)*(y 8) + (-9/80:ℝ)*(y 9) + (-5/48:ℝ)*(y 10) + (-23/240:ℝ)*(y 11) + (-7/80:ℝ)*(y 12) + (-19/240:ℝ)*(y 13) + (-17/240:ℝ)*(y 14) + (-1/16:ℝ)*(y 15) + (g 2)≤0)
    (row115:(-3/8:ℝ)*(y 0) + (-41/120:ℝ)*(y 1) + (-521/1680:ℝ)*(y 2) + (-157/560:ℝ)*(y 3) + (-53/210:ℝ)*(y 4) + (-19/84:ℝ)*(y 5) + (-113/560:ℝ)*(y 6) + (-43/240:ℝ)*(y 7) + (-19/120:ℝ)*(y 8) + (-39/280:ℝ)*(y 9) + (-41/336:ℝ)*(y 10) + (-179/1680:ℝ)*(y 11) + (-13/140:ℝ)*(y 12) + (-17/210:ℝ)*(y 13) + (-17/240:ℝ)*(y 14) + (-1/16:ℝ)*(y 15) + (g 3)≤0)
    (row116:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 4)≤0)
    (row117:(-5/8:ℝ)*(y 0) + (-13/24:ℝ)*(y 1) + (-157/336:ℝ)*(y 2) + (-2921/7280:ℝ)*(y 3) + (-1873/5460:ℝ)*(y 4) + (-319/1092:ℝ)*(y 5) + (-361/1456:ℝ)*(y 6) + (-131/624:ℝ)*(y 7) + (-277/1560:ℝ)*(y 8) + (-547/3640:ℝ)*(y 9) + (-557/4368:ℝ)*(y 10) + (-475/4368:ℝ)*(y 11) + (-17/182:ℝ)*(y 12) + (-17/210:ℝ)*(y 13) + (-17/240:ℝ)*(y 14) + (-1/16:ℝ)*(y 15) + (g 4)≤0)
    (row118:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 5)≤0)
    (row120:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 6)≤0)
    (row122:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 7)≤0)
    (row124:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 8)≤0)
    (row126:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 9)≤0)
    (row128:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 10)≤0)
    (row130:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 11)≤0)
    (row132:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 12)≤0)
    (row134:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 13)≤0)
    (row136:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 14)≤0)
    (row138:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 15)≤0)
    (row140:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 16)≤0)
    : (-29/3655:ℝ)*B + (-29/3655:ℝ)*C + (-29/10965:ℝ)*(y 0) + (-29/21930:ℝ)*(y 1) + (-29/36550:ℝ)*(y 2) + (-29/54825:ℝ)*(y 3) + (-29/76755:ℝ)*(y 4) + (-29/102340:ℝ)*(y 5) + (-29/131580:ℝ)*(y 6) + (-29/164475:ℝ)*(y 7) + (-29/201025:ℝ)*(y 8) + (-29/241230:ℝ)*(y 9) + (-29/285090:ℝ)*(y 10) + (-29/332605:ℝ)*(y 11) + (-29/383775:ℝ)*(y 12) + (-29/438600:ℝ)*(y 13) + (-29/497080:ℝ)*(y 14) + (-29/559215:ℝ)*(y 15) + (1/306:ℝ)*(g 1) + (1/306:ℝ)*(g 2) + (1/306:ℝ)*(g 3) + (1/306:ℝ)*(g 4) + (1/306:ℝ)*(g 5) + (1/306:ℝ)*(g 6) + (1/306:ℝ)*(g 7) + (1/306:ℝ)*(g 8) + (1/306:ℝ)*(g 9) + (1/306:ℝ)*(g 10) + (1/306:ℝ)*(g 11) + (1/306:ℝ)*(g 12) + (1/306:ℝ)*(g 13) + (1/306:ℝ)*(g 14) + (1/306:ℝ)*(g 15) + (1/306:ℝ)*(g 16)≤0:=by
    linear_combination (23/350880:ℝ)*row1 + (847/1052640:ℝ)*row3 + (239/526320:ℝ)*row6 + (29/35088:ℝ)*row10 + (5927/3070200:ℝ)*row14 + (3371/18421200:ℝ)*row17 + (47721/26608400:ℝ)*row21 + (9127/39912600:ℝ)*row24 + (745/532168:ℝ)*row28 + (383/1064336:ℝ)*row31 + (4871/5321680:ℝ)*row35 + (2081/3991260:ℝ)*row38 + (3277/7982520:ℝ)*row42 + (1943/2817360:ℝ)*row45 + (309/7602400:ℝ)*row50 + (18541/22807200:ℝ)*row52 + (34129/125439600:ℝ)*row57 + (1018/1383525:ℝ)*row59 + (34093/35123088:ℝ)*row65 + (18901/105369264:ℝ)*row66 + (10841/15965040:ℝ)*row71 + (3593/5986890:ℝ)*row73 + (27241/31930080:ℝ)*row78 + (51929/95790240:ℝ)*row80 + (3833/3801200:ℝ)*row85 + (233/475150:ℝ)*row87 + (111511/125439600:ℝ)*row92 + (2099/4084080:ℝ)*row93 + (13723/73173100:ℝ)*row94 + (63/49708:ℝ)*row99 + (241/596496:ℝ)*row101 + (2733/1988320:ℝ)*row106 + (2197/5964960:ℝ)*row108 + (1/306:ℝ)*row111 + (1/306:ℝ)*row113 + (1/306:ℝ)*row115 + (1/2193:ℝ)*row116 + (37/13158:ℝ)*row117 + (1/306:ℝ)*row118 + (1/306:ℝ)*row120 + (1/306:ℝ)*row122 + (1/306:ℝ)*row124 + (1/306:ℝ)*row126 + (1/306:ℝ)*row128 + (1/306:ℝ)*row130 + (1/306:ℝ)*row132 + (1/306:ℝ)*row134 + (1/306:ℝ)*row136 + (1/306:ℝ)*row138 + (1/306:ℝ)*row140

/-- Same sharp bound from subset-cardinality averages. -/
theorem average_exact_active_16_sorted {F:ℝ→ℝ}{c:Fin 16→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 16)),(c i:ℝ)≤B)
    (act:∀ i:Fin 16, B≤F (c i))(sorted:Antitone c):
    3597*M.RB univ≤3655*M.HB univ:=by
  let x:Fin 16→ℝ:=fun i=>deficit F B (c i)
  let y:Fin 16→ℝ:=fun i=>surplus F B (c i)
  let g:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetG M)
  let v:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetV M)
  have v0:v 0=0:=by
    simp [v,subsetAvg_zero,subsetV_empty M muB]
  have enum:(univ:Finset (Fin 16))=({0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16)):=by decide
  have w1:subsetAvg (univ:Finset (Fin 16)) 1 (fun T=>F (top c T)-B)=(1/16:ℝ)*(y 0) + (1/16:ℝ)*(y 1) + (1/16:ℝ)*(y 2) + (1/16:ℝ)*(y 3) + (1/16:ℝ)*(y 4) + (1/16:ℝ)*(y 5) + (1/16:ℝ)*(y 6) + (1/16:ℝ)*(y 7) + (1/16:ℝ)*(y 8) + (1/16:ℝ)*(y 9) + (1/16:ℝ)*(y 10) + (1/16:ℝ)*(y 11) + (1/16:ℝ)*(y 12) + (1/16:ℝ)*(y 13) + (1/16:ℝ)*(y 14) + (1/16:ℝ)*(y 15):=by
    rw [averaged_rank_max c sorted F B 0]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 16)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (1:Fin 16)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (2:Fin 16)∉({3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (3:Fin 16)∉({4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (4:Fin 16)∉({5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (5:Fin 16)∉({6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (6:Fin 16)∉({7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (7:Fin 16)∉({8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (8:Fin 16)∉({9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (9:Fin 16)∉({10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (10:Fin 16)∉({11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (11:Fin 16)∉({12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (12:Fin 16)∉({13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (13:Fin 16)∉({14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (14:Fin 16)∉({15}:Finset (Fin 16))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v1:v 1=(1/16:ℝ)*(y 0) + (1/16:ℝ)*(y 1) + (1/16:ℝ)*(y 2) + (1/16:ℝ)*(y 3) + (1/16:ℝ)*(y 4) + (1/16:ℝ)*(y 5) + (1/16:ℝ)*(y 6) + (1/16:ℝ)*(y 7) + (1/16:ℝ)*(y 8) + (1/16:ℝ)*(y 9) + (1/16:ℝ)*(y 10) + (1/16:ℝ)*(y 11) + (1/16:ℝ)*(y 12) + (1/16:ℝ)*(y 13) + (1/16:ℝ)*(y 14) + (1/16:ℝ)*(y 15):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 0 (by simp)
    change v 1=subsetAvg univ 1 (fun T=>F (top c T)-B)+v 0 at H
    linarith only [H,w1,v0]
  have w2:subsetAvg (univ:Finset (Fin 16)) 2 (fun T=>F (top c T)-B)=(1/8:ℝ)*(y 0) + (7/60:ℝ)*(y 1) + (13/120:ℝ)*(y 2) + (1/10:ℝ)*(y 3) + (11/120:ℝ)*(y 4) + (1/12:ℝ)*(y 5) + (3/40:ℝ)*(y 6) + (1/15:ℝ)*(y 7) + (7/120:ℝ)*(y 8) + (1/20:ℝ)*(y 9) + (1/24:ℝ)*(y 10) + (1/30:ℝ)*(y 11) + (1/40:ℝ)*(y 12) + (1/60:ℝ)*(y 13) + (1/120:ℝ)*(y 14):=by
    rw [averaged_rank_max c sorted F B 1]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 16)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (1:Fin 16)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (2:Fin 16)∉({3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (3:Fin 16)∉({4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (4:Fin 16)∉({5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (5:Fin 16)∉({6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (6:Fin 16)∉({7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (7:Fin 16)∉({8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (8:Fin 16)∉({9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (9:Fin 16)∉({10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (10:Fin 16)∉({11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (11:Fin 16)∉({12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (12:Fin 16)∉({13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (13:Fin 16)∉({14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (14:Fin 16)∉({15}:Finset (Fin 16))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v2:v 2=(3/16:ℝ)*(y 0) + (43/240:ℝ)*(y 1) + (41/240:ℝ)*(y 2) + (13/80:ℝ)*(y 3) + (37/240:ℝ)*(y 4) + (7/48:ℝ)*(y 5) + (11/80:ℝ)*(y 6) + (31/240:ℝ)*(y 7) + (29/240:ℝ)*(y 8) + (9/80:ℝ)*(y 9) + (5/48:ℝ)*(y 10) + (23/240:ℝ)*(y 11) + (7/80:ℝ)*(y 12) + (19/240:ℝ)*(y 13) + (17/240:ℝ)*(y 14) + (1/16:ℝ)*(y 15):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 1 (by simp)
    change v 2=subsetAvg univ 2 (fun T=>F (top c T)-B)+v 1 at H
    linarith only [H,w2,v1]
  have w3:subsetAvg (univ:Finset (Fin 16)) 3 (fun T=>F (top c T)-B)=(3/16:ℝ)*(y 0) + (13/80:ℝ)*(y 1) + (39/280:ℝ)*(y 2) + (33/280:ℝ)*(y 3) + (11/112:ℝ)*(y 4) + (9/112:ℝ)*(y 5) + (9/140:ℝ)*(y 6) + (1/20:ℝ)*(y 7) + (3/80:ℝ)*(y 8) + (3/112:ℝ)*(y 9) + (1/56:ℝ)*(y 10) + (3/280:ℝ)*(y 11) + (3/560:ℝ)*(y 12) + (1/560:ℝ)*(y 13):=by
    rw [averaged_rank_max c sorted F B 2]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 16)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (1:Fin 16)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (2:Fin 16)∉({3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (3:Fin 16)∉({4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (4:Fin 16)∉({5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (5:Fin 16)∉({6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (6:Fin 16)∉({7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (7:Fin 16)∉({8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (8:Fin 16)∉({9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (9:Fin 16)∉({10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (10:Fin 16)∉({11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (11:Fin 16)∉({12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (12:Fin 16)∉({13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (13:Fin 16)∉({14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (14:Fin 16)∉({15}:Finset (Fin 16))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v3:v 3=(3/8:ℝ)*(y 0) + (41/120:ℝ)*(y 1) + (521/1680:ℝ)*(y 2) + (157/560:ℝ)*(y 3) + (53/210:ℝ)*(y 4) + (19/84:ℝ)*(y 5) + (113/560:ℝ)*(y 6) + (43/240:ℝ)*(y 7) + (19/120:ℝ)*(y 8) + (39/280:ℝ)*(y 9) + (41/336:ℝ)*(y 10) + (179/1680:ℝ)*(y 11) + (13/140:ℝ)*(y 12) + (17/210:ℝ)*(y 13) + (17/240:ℝ)*(y 14) + (1/16:ℝ)*(y 15):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 2 (by simp)
    change v 3=subsetAvg univ 3 (fun T=>F (top c T)-B)+v 2 at H
    linarith only [H,w3,v2]
  have w4:subsetAvg (univ:Finset (Fin 16)) 4 (fun T=>F (top c T)-B)=(1/4:ℝ)*(y 0) + (1/5:ℝ)*(y 1) + (11/70:ℝ)*(y 2) + (11/91:ℝ)*(y 3) + (33/364:ℝ)*(y 4) + (6/91:ℝ)*(y 5) + (3/65:ℝ)*(y 6) + (2/65:ℝ)*(y 7) + (1/52:ℝ)*(y 8) + (1/91:ℝ)*(y 9) + (1/182:ℝ)*(y 10) + (1/455:ℝ)*(y 11) + (1/1820:ℝ)*(y 12):=by
    rw [averaged_rank_max c sorted F B 3]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 16)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (1:Fin 16)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (2:Fin 16)∉({3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (3:Fin 16)∉({4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (4:Fin 16)∉({5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (5:Fin 16)∉({6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (6:Fin 16)∉({7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (7:Fin 16)∉({8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (8:Fin 16)∉({9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (9:Fin 16)∉({10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (10:Fin 16)∉({11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (11:Fin 16)∉({12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (12:Fin 16)∉({13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (13:Fin 16)∉({14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (14:Fin 16)∉({15}:Finset (Fin 16))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v4:v 4=(5/8:ℝ)*(y 0) + (13/24:ℝ)*(y 1) + (157/336:ℝ)*(y 2) + (2921/7280:ℝ)*(y 3) + (1873/5460:ℝ)*(y 4) + (319/1092:ℝ)*(y 5) + (361/1456:ℝ)*(y 6) + (131/624:ℝ)*(y 7) + (277/1560:ℝ)*(y 8) + (547/3640:ℝ)*(y 9) + (557/4368:ℝ)*(y 10) + (475/4368:ℝ)*(y 11) + (17/182:ℝ)*(y 12) + (17/210:ℝ)*(y 13) + (17/240:ℝ)*(y 14) + (1/16:ℝ)*(y 15):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 3 (by simp)
    change v 4=subsetAvg univ 4 (fun T=>F (top c T)-B)+v 3 at H
    linarith only [H,w4,v3]
  have w5:subsetAvg (univ:Finset (Fin 16)) 5 (fun T=>F (top c T)-B)=(5/16:ℝ)*(y 0) + (11/48:ℝ)*(y 1) + (55/336:ℝ)*(y 2) + (165/1456:ℝ)*(y 3) + (55/728:ℝ)*(y 4) + (5/104:ℝ)*(y 5) + (3/104:ℝ)*(y 6) + (5/312:ℝ)*(y 7) + (5/624:ℝ)*(y 8) + (5/1456:ℝ)*(y 9) + (5/4368:ℝ)*(y 10) + (1/4368:ℝ)*(y 11):=by
    rw [averaged_rank_max c sorted F B 4]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 16)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (1:Fin 16)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (2:Fin 16)∉({3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (3:Fin 16)∉({4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (4:Fin 16)∉({5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (5:Fin 16)∉({6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (6:Fin 16)∉({7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (7:Fin 16)∉({8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (8:Fin 16)∉({9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (9:Fin 16)∉({10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (10:Fin 16)∉({11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (11:Fin 16)∉({12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (12:Fin 16)∉({13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (13:Fin 16)∉({14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (14:Fin 16)∉({15}:Finset (Fin 16))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v5:v 5=(15/16:ℝ)*(y 0) + (37/48:ℝ)*(y 1) + (53/84:ℝ)*(y 2) + (1873/3640:ℝ)*(y 3) + (653/1560:ℝ)*(y 4) + (743/2184:ℝ)*(y 5) + (31/112:ℝ)*(y 6) + (47/208:ℝ)*(y 7) + (193/1040:ℝ)*(y 8) + (1119/7280:ℝ)*(y 9) + (281/2184:ℝ)*(y 10) + (17/156:ℝ)*(y 11) + (17/182:ℝ)*(y 12) + (17/210:ℝ)*(y 13) + (17/240:ℝ)*(y 14) + (1/16:ℝ)*(y 15):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 4 (by simp)
    change v 5=subsetAvg univ 5 (fun T=>F (top c T)-B)+v 4 at H
    linarith only [H,w5,v4]
  have w6:subsetAvg (univ:Finset (Fin 16)) 6 (fun T=>F (top c T)-B)=(3/8:ℝ)*(y 0) + (1/4:ℝ)*(y 1) + (9/56:ℝ)*(y 2) + (9/91:ℝ)*(y 3) + (3/52:ℝ)*(y 4) + (9/286:ℝ)*(y 5) + (9/572:ℝ)*(y 6) + (1/143:ℝ)*(y 7) + (3/1144:ℝ)*(y 8) + (3/4004:ℝ)*(y 9) + (1/8008:ℝ)*(y 10):=by
    rw [averaged_rank_max c sorted F B 5]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 16)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (1:Fin 16)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (2:Fin 16)∉({3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (3:Fin 16)∉({4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (4:Fin 16)∉({5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (5:Fin 16)∉({6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (6:Fin 16)∉({7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (7:Fin 16)∉({8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (8:Fin 16)∉({9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (9:Fin 16)∉({10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (10:Fin 16)∉({11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (11:Fin 16)∉({12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (12:Fin 16)∉({13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (13:Fin 16)∉({14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (14:Fin 16)∉({15}:Finset (Fin 16))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v6:v 6=(21/16:ℝ)*(y 0) + (49/48:ℝ)*(y 1) + (19/24:ℝ)*(y 2) + (319/520:ℝ)*(y 3) + (743/1560:ℝ)*(y 4) + (8929/24024:ℝ)*(y 5) + (4685/16016:ℝ)*(y 6) + (41/176:ℝ)*(y 7) + (2153/11440:ℝ)*(y 8) + (1767/11440:ℝ)*(y 9) + (17/132:ℝ)*(y 10) + (17/156:ℝ)*(y 11) + (17/182:ℝ)*(y 12) + (17/210:ℝ)*(y 13) + (17/240:ℝ)*(y 14) + (1/16:ℝ)*(y 15):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 5 (by simp)
    change v 6=subsetAvg univ 6 (fun T=>F (top c T)-B)+v 5 at H
    linarith only [H,w6,v5]
  have w7:subsetAvg (univ:Finset (Fin 16)) 7 (fun T=>F (top c T)-B)=(7/16:ℝ)*(y 0) + (21/80:ℝ)*(y 1) + (3/20:ℝ)*(y 2) + (21/260:ℝ)*(y 3) + (21/520:ℝ)*(y 4) + (21/1144:ℝ)*(y 5) + (21/2860:ℝ)*(y 6) + (7/2860:ℝ)*(y 7) + (7/11440:ℝ)*(y 8) + (1/11440:ℝ)*(y 9):=by
    rw [averaged_rank_max c sorted F B 6]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 16)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (1:Fin 16)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (2:Fin 16)∉({3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (3:Fin 16)∉({4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (4:Fin 16)∉({5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (5:Fin 16)∉({6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (6:Fin 16)∉({7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (7:Fin 16)∉({8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (8:Fin 16)∉({9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (9:Fin 16)∉({10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (10:Fin 16)∉({11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (11:Fin 16)∉({12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (12:Fin 16)∉({13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (13:Fin 16)∉({14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (14:Fin 16)∉({15}:Finset (Fin 16))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v7:v 7=(7/4:ℝ)*(y 0) + (77/60:ℝ)*(y 1) + (113/120:ℝ)*(y 2) + (361/520:ℝ)*(y 3) + (31/60:ℝ)*(y 4) + (4685/12012:ℝ)*(y 5) + (2183/7280:ℝ)*(y 6) + (2693/11440:ℝ)*(y 7) + (27/143:ℝ)*(y 8) + (17/110:ℝ)*(y 9) + (17/132:ℝ)*(y 10) + (17/156:ℝ)*(y 11) + (17/182:ℝ)*(y 12) + (17/210:ℝ)*(y 13) + (17/240:ℝ)*(y 14) + (1/16:ℝ)*(y 15):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 6 (by simp)
    change v 7=subsetAvg univ 7 (fun T=>F (top c T)-B)+v 6 at H
    linarith only [H,w7,v6]
  have w8:subsetAvg (univ:Finset (Fin 16)) 8 (fun T=>F (top c T)-B)=(1/2:ℝ)*(y 0) + (4/15:ℝ)*(y 1) + (2/15:ℝ)*(y 2) + (4/65:ℝ)*(y 3) + (1/39:ℝ)*(y 4) + (4/429:ℝ)*(y 5) + (2/715:ℝ)*(y 6) + (4/6435:ℝ)*(y 7) + (1/12870:ℝ)*(y 8):=by
    rw [averaged_rank_max c sorted F B 7]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 16)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (1:Fin 16)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (2:Fin 16)∉({3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (3:Fin 16)∉({4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (4:Fin 16)∉({5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (5:Fin 16)∉({6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (6:Fin 16)∉({7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (7:Fin 16)∉({8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (8:Fin 16)∉({9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (9:Fin 16)∉({10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (10:Fin 16)∉({11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (11:Fin 16)∉({12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (12:Fin 16)∉({13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (13:Fin 16)∉({14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (14:Fin 16)∉({15}:Finset (Fin 16))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v8:v 8=(9/4:ℝ)*(y 0) + (31/20:ℝ)*(y 1) + (43/40:ℝ)*(y 2) + (393/520:ℝ)*(y 3) + (141/260:ℝ)*(y 4) + (123/308:ℝ)*(y 5) + (24237/80080:ℝ)*(y 6) + (24301/102960:ℝ)*(y 7) + (17/90:ℝ)*(y 8) + (17/110:ℝ)*(y 9) + (17/132:ℝ)*(y 10) + (17/156:ℝ)*(y 11) + (17/182:ℝ)*(y 12) + (17/210:ℝ)*(y 13) + (17/240:ℝ)*(y 14) + (1/16:ℝ)*(y 15):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 7 (by simp)
    change v 8=subsetAvg univ 8 (fun T=>F (top c T)-B)+v 7 at H
    linarith only [H,w8,v7]
  have w9:subsetAvg (univ:Finset (Fin 16)) 9 (fun T=>F (top c T)-B)=(9/16:ℝ)*(y 0) + (21/80:ℝ)*(y 1) + (9/80:ℝ)*(y 2) + (9/208:ℝ)*(y 3) + (3/208:ℝ)*(y 4) + (9/2288:ℝ)*(y 5) + (9/11440:ℝ)*(y 6) + (1/11440:ℝ)*(y 7):=by
    rw [averaged_rank_max c sorted F B 8]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 16)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (1:Fin 16)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (2:Fin 16)∉({3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (3:Fin 16)∉({4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (4:Fin 16)∉({5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (5:Fin 16)∉({6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (6:Fin 16)∉({7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (7:Fin 16)∉({8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (8:Fin 16)∉({9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (9:Fin 16)∉({10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (10:Fin 16)∉({11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (11:Fin 16)∉({12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (12:Fin 16)∉({13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (13:Fin 16)∉({14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (14:Fin 16)∉({15}:Finset (Fin 16))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v9:v 9=(45/16:ℝ)*(y 0) + (29/16:ℝ)*(y 1) + (19/16:ℝ)*(y 2) + (831/1040:ℝ)*(y 3) + (579/1040:ℝ)*(y 4) + (6459/16016:ℝ)*(y 5) + (1215/4004:ℝ)*(y 6) + (17/72:ℝ)*(y 7) + (17/90:ℝ)*(y 8) + (17/110:ℝ)*(y 9) + (17/132:ℝ)*(y 10) + (17/156:ℝ)*(y 11) + (17/182:ℝ)*(y 12) + (17/210:ℝ)*(y 13) + (17/240:ℝ)*(y 14) + (1/16:ℝ)*(y 15):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 8 (by simp)
    change v 9=subsetAvg univ 9 (fun T=>F (top c T)-B)+v 8 at H
    linarith only [H,w9,v8]
  have w10:subsetAvg (univ:Finset (Fin 16)) 10 (fun T=>F (top c T)-B)=(5/8:ℝ)*(y 0) + (1/4:ℝ)*(y 1) + (5/56:ℝ)*(y 2) + (5/182:ℝ)*(y 3) + (5/728:ℝ)*(y 4) + (5/4004:ℝ)*(y 5) + (1/8008:ℝ)*(y 6):=by
    rw [averaged_rank_max c sorted F B 9]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 16)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (1:Fin 16)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (2:Fin 16)∉({3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (3:Fin 16)∉({4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (4:Fin 16)∉({5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (5:Fin 16)∉({6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (6:Fin 16)∉({7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (7:Fin 16)∉({8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (8:Fin 16)∉({9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (9:Fin 16)∉({10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (10:Fin 16)∉({11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (11:Fin 16)∉({12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (12:Fin 16)∉({13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (13:Fin 16)∉({14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (14:Fin 16)∉({15}:Finset (Fin 16))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v10:v 10=(55/16:ℝ)*(y 0) + (33/16:ℝ)*(y 1) + (143/112:ℝ)*(y 2) + (6017/7280:ℝ)*(y 3) + (4103/7280:ℝ)*(y 4) + (589/1456:ℝ)*(y 5) + (17/56:ℝ)*(y 6) + (17/72:ℝ)*(y 7) + (17/90:ℝ)*(y 8) + (17/110:ℝ)*(y 9) + (17/132:ℝ)*(y 10) + (17/156:ℝ)*(y 11) + (17/182:ℝ)*(y 12) + (17/210:ℝ)*(y 13) + (17/240:ℝ)*(y 14) + (1/16:ℝ)*(y 15):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 9 (by simp)
    change v 10=subsetAvg univ 10 (fun T=>F (top c T)-B)+v 9 at H
    linarith only [H,w10,v9]
  have w11:subsetAvg (univ:Finset (Fin 16)) 11 (fun T=>F (top c T)-B)=(11/16:ℝ)*(y 0) + (11/48:ℝ)*(y 1) + (11/168:ℝ)*(y 2) + (11/728:ℝ)*(y 3) + (11/4368:ℝ)*(y 4) + (1/4368:ℝ)*(y 5):=by
    rw [averaged_rank_max c sorted F B 10]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 16)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (1:Fin 16)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (2:Fin 16)∉({3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (3:Fin 16)∉({4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (4:Fin 16)∉({5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (5:Fin 16)∉({6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (6:Fin 16)∉({7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (7:Fin 16)∉({8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (8:Fin 16)∉({9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (9:Fin 16)∉({10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (10:Fin 16)∉({11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (11:Fin 16)∉({12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (12:Fin 16)∉({13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (13:Fin 16)∉({14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (14:Fin 16)∉({15}:Finset (Fin 16))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v11:v 11=(33/8:ℝ)*(y 0) + (55/24:ℝ)*(y 1) + (451/336:ℝ)*(y 2) + (6127/7280:ℝ)*(y 3) + (3091/5460:ℝ)*(y 4) + (17/42:ℝ)*(y 5) + (17/56:ℝ)*(y 6) + (17/72:ℝ)*(y 7) + (17/90:ℝ)*(y 8) + (17/110:ℝ)*(y 9) + (17/132:ℝ)*(y 10) + (17/156:ℝ)*(y 11) + (17/182:ℝ)*(y 12) + (17/210:ℝ)*(y 13) + (17/240:ℝ)*(y 14) + (1/16:ℝ)*(y 15):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 10 (by simp)
    change v 11=subsetAvg univ 11 (fun T=>F (top c T)-B)+v 10 at H
    linarith only [H,w11,v10]
  have w12:subsetAvg (univ:Finset (Fin 16)) 12 (fun T=>F (top c T)-B)=(3/4:ℝ)*(y 0) + (1/5:ℝ)*(y 1) + (3/70:ℝ)*(y 2) + (3/455:ℝ)*(y 3) + (1/1820:ℝ)*(y 4):=by
    rw [averaged_rank_max c sorted F B 11]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 16)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (1:Fin 16)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (2:Fin 16)∉({3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (3:Fin 16)∉({4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (4:Fin 16)∉({5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (5:Fin 16)∉({6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (6:Fin 16)∉({7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (7:Fin 16)∉({8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (8:Fin 16)∉({9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (9:Fin 16)∉({10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (10:Fin 16)∉({11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (11:Fin 16)∉({12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (12:Fin 16)∉({13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (13:Fin 16)∉({14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (14:Fin 16)∉({15}:Finset (Fin 16))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v12:v 12=(39/8:ℝ)*(y 0) + (299/120:ℝ)*(y 1) + (2327/1680:ℝ)*(y 2) + (95/112:ℝ)*(y 3) + (17/30:ℝ)*(y 4) + (17/42:ℝ)*(y 5) + (17/56:ℝ)*(y 6) + (17/72:ℝ)*(y 7) + (17/90:ℝ)*(y 8) + (17/110:ℝ)*(y 9) + (17/132:ℝ)*(y 10) + (17/156:ℝ)*(y 11) + (17/182:ℝ)*(y 12) + (17/210:ℝ)*(y 13) + (17/240:ℝ)*(y 14) + (1/16:ℝ)*(y 15):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 11 (by simp)
    change v 12=subsetAvg univ 12 (fun T=>F (top c T)-B)+v 11 at H
    linarith only [H,w12,v11]
  have w13:subsetAvg (univ:Finset (Fin 16)) 13 (fun T=>F (top c T)-B)=(13/16:ℝ)*(y 0) + (13/80:ℝ)*(y 1) + (13/560:ℝ)*(y 2) + (1/560:ℝ)*(y 3):=by
    rw [averaged_rank_max c sorted F B 12]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 16)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (1:Fin 16)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (2:Fin 16)∉({3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (3:Fin 16)∉({4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (4:Fin 16)∉({5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (5:Fin 16)∉({6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (6:Fin 16)∉({7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (7:Fin 16)∉({8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (8:Fin 16)∉({9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (9:Fin 16)∉({10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (10:Fin 16)∉({11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (11:Fin 16)∉({12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (12:Fin 16)∉({13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (13:Fin 16)∉({14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (14:Fin 16)∉({15}:Finset (Fin 16))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v13:v 13=(91/16:ℝ)*(y 0) + (637/240:ℝ)*(y 1) + (169/120:ℝ)*(y 2) + (17/20:ℝ)*(y 3) + (17/30:ℝ)*(y 4) + (17/42:ℝ)*(y 5) + (17/56:ℝ)*(y 6) + (17/72:ℝ)*(y 7) + (17/90:ℝ)*(y 8) + (17/110:ℝ)*(y 9) + (17/132:ℝ)*(y 10) + (17/156:ℝ)*(y 11) + (17/182:ℝ)*(y 12) + (17/210:ℝ)*(y 13) + (17/240:ℝ)*(y 14) + (1/16:ℝ)*(y 15):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 12 (by simp)
    change v 13=subsetAvg univ 13 (fun T=>F (top c T)-B)+v 12 at H
    linarith only [H,w13,v12]
  have w14:subsetAvg (univ:Finset (Fin 16)) 14 (fun T=>F (top c T)-B)=(7/8:ℝ)*(y 0) + (7/60:ℝ)*(y 1) + (1/120:ℝ)*(y 2):=by
    rw [averaged_rank_max c sorted F B 13]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 16)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (1:Fin 16)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (2:Fin 16)∉({3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (3:Fin 16)∉({4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (4:Fin 16)∉({5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (5:Fin 16)∉({6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (6:Fin 16)∉({7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (7:Fin 16)∉({8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (8:Fin 16)∉({9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (9:Fin 16)∉({10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (10:Fin 16)∉({11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (11:Fin 16)∉({12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (12:Fin 16)∉({13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (13:Fin 16)∉({14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (14:Fin 16)∉({15}:Finset (Fin 16))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v14:v 14=(105/16:ℝ)*(y 0) + (133/48:ℝ)*(y 1) + (17/12:ℝ)*(y 2) + (17/20:ℝ)*(y 3) + (17/30:ℝ)*(y 4) + (17/42:ℝ)*(y 5) + (17/56:ℝ)*(y 6) + (17/72:ℝ)*(y 7) + (17/90:ℝ)*(y 8) + (17/110:ℝ)*(y 9) + (17/132:ℝ)*(y 10) + (17/156:ℝ)*(y 11) + (17/182:ℝ)*(y 12) + (17/210:ℝ)*(y 13) + (17/240:ℝ)*(y 14) + (1/16:ℝ)*(y 15):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 13 (by simp)
    change v 14=subsetAvg univ 14 (fun T=>F (top c T)-B)+v 13 at H
    linarith only [H,w14,v13]
  have w15:subsetAvg (univ:Finset (Fin 16)) 15 (fun T=>F (top c T)-B)=(15/16:ℝ)*(y 0) + (1/16:ℝ)*(y 1):=by
    rw [averaged_rank_max c sorted F B 14]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 16)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (1:Fin 16)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (2:Fin 16)∉({3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (3:Fin 16)∉({4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (4:Fin 16)∉({5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (5:Fin 16)∉({6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (6:Fin 16)∉({7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (7:Fin 16)∉({8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (8:Fin 16)∉({9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (9:Fin 16)∉({10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (10:Fin 16)∉({11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (11:Fin 16)∉({12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (12:Fin 16)∉({13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (13:Fin 16)∉({14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (14:Fin 16)∉({15}:Finset (Fin 16))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v15:v 15=(15/2:ℝ)*(y 0) + (17/6:ℝ)*(y 1) + (17/12:ℝ)*(y 2) + (17/20:ℝ)*(y 3) + (17/30:ℝ)*(y 4) + (17/42:ℝ)*(y 5) + (17/56:ℝ)*(y 6) + (17/72:ℝ)*(y 7) + (17/90:ℝ)*(y 8) + (17/110:ℝ)*(y 9) + (17/132:ℝ)*(y 10) + (17/156:ℝ)*(y 11) + (17/182:ℝ)*(y 12) + (17/210:ℝ)*(y 13) + (17/240:ℝ)*(y 14) + (1/16:ℝ)*(y 15):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 14 (by simp)
    change v 15=subsetAvg univ 15 (fun T=>F (top c T)-B)+v 14 at H
    linarith only [H,w15,v14]
  have w16:subsetAvg (univ:Finset (Fin 16)) 16 (fun T=>F (top c T)-B)=(y 0):=by
    rw [averaged_rank_max c sorted F B 15]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 16)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (1:Fin 16)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (2:Fin 16)∉({3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (3:Fin 16)∉({4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (4:Fin 16)∉({5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (5:Fin 16)∉({6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (6:Fin 16)∉({7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (7:Fin 16)∉({8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (8:Fin 16)∉({9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (9:Fin 16)∉({10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (10:Fin 16)∉({11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (11:Fin 16)∉({12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (12:Fin 16)∉({13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (13:Fin 16)∉({14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (14:Fin 16)∉({15}:Finset (Fin 16))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v16:v 16=(17/2:ℝ)*(y 0) + (17/6:ℝ)*(y 1) + (17/12:ℝ)*(y 2) + (17/20:ℝ)*(y 3) + (17/30:ℝ)*(y 4) + (17/42:ℝ)*(y 5) + (17/56:ℝ)*(y 6) + (17/72:ℝ)*(y 7) + (17/90:ℝ)*(y 8) + (17/110:ℝ)*(y 9) + (17/132:ℝ)*(y 10) + (17/156:ℝ)*(y 11) + (17/182:ℝ)*(y 12) + (17/210:ℝ)*(y 13) + (17/240:ℝ)*(y 14) + (1/16:ℝ)*(y 15):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 15 (by simp)
    change v 16=subsetAvg univ 16 (fun T=>F (top c T)-B)+v 15 at H
    linarith only [H,w16,v15]
  have row1:-1*B + (F 0) + (x 0)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 0:ℝ)]
  have row3:-1*(F B) + 3*(x 0) + 2*(y 0)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 0)) (bounds 0 (mem_univ _)) muB (act 0)).2.2.2]
  have row6:-1*(y 0) + (y 1)≤0:=by
    have Q:(c 1:ℝ)≤c 0:=by exact_mod_cast sorted (by decide : (0:Fin 16)≤1)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row10:-1*(F B) + 3*(x 1) + 2*(y 1)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 1)) (bounds 1 (mem_univ _)) muB (act 1)).2.2.2]
  have row14:-1*(F 0) + (x 2) + (y 2)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 2))]
  have row17:-1*(F B) + 3*(x 2) + 2*(y 2)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 2)) (bounds 2 (mem_univ _)) muB (act 2)).2.2.2]
  have row21:-1*(F 0) + (x 3) + (y 3)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 3))]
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
  have row38:-1*(F B) + 3*(x 5) + 2*(y 5)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 5)) (bounds 5 (mem_univ _)) muB (act 5)).2.2.2]
  have row42:-1*(F 0) + (x 6) + (y 6)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 6))]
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
  have row65:-1*B + 2*(x 9) + (y 9)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 9)) (bounds 9 (mem_univ _)) muB (act 9)).2.2.1]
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
  have row93:-1*B + 2*(x 13) + (y 13)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 13)) (bounds 13 (mem_univ _)) muB (act 13)).2.2.1]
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
  have avgX:xAvg F B c univ=(1/16:ℝ)*(x 0) + (1/16:ℝ)*(x 1) + (1/16:ℝ)*(x 2) + (1/16:ℝ)*(x 3) + (1/16:ℝ)*(x 4) + (1/16:ℝ)*(x 5) + (1/16:ℝ)*(x 6) + (1/16:ℝ)*(x 7) + (1/16:ℝ)*(x 8) + (1/16:ℝ)*(x 9) + (1/16:ℝ)*(x 10) + (1/16:ℝ)*(x 11) + (1/16:ℝ)*(x 12) + (1/16:ℝ)*(x 13) + (1/16:ℝ)*(x 14) + (1/16:ℝ)*(x 15):=by
    unfold xAvg average
    simp only [card_univ,Fintype.card_fin]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 16)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (1:Fin 16)∉({2,3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (2:Fin 16)∉({3,4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (3:Fin 16)∉({4,5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (4:Fin 16)∉({5,6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (5:Fin 16)∉({6,7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (6:Fin 16)∉({7,8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (7:Fin 16)∉({8,9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (8:Fin 16)∉({9,10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (9:Fin 16)∉({10,11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (10:Fin 16)∉({11,12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (11:Fin 16)∉({12,13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (12:Fin 16)∉({13,14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (13:Fin 16)∉({14,15}:Finset (Fin 16))),Finset.sum_insert (by decide : (14:Fin 16)∉({15}:Finset (Fin 16))),Finset.sum_singleton]
    norm_num [x] <;> ring
  have row111:(-1/16:ℝ)*(y 0) + (-1/16:ℝ)*(y 1) + (-1/16:ℝ)*(y 2) + (-1/16:ℝ)*(y 3) + (-1/16:ℝ)*(y 4) + (-1/16:ℝ)*(y 5) + (-1/16:ℝ)*(y 6) + (-1/16:ℝ)*(y 7) + (-1/16:ℝ)*(y 8) + (-1/16:ℝ)*(y 9) + (-1/16:ℝ)*(y 10) + (-1/16:ℝ)*(y 11) + (-1/16:ℝ)*(y 12) + (-1/16:ℝ)*(y 13) + (-1/16:ℝ)*(y 14) + (-1/16:ℝ)*(y 15) + (g 1)≤0:=by
    have A:=averaged_G_le_V M 1
    change g 1≤v 1 at A
    rw [v1] at A
    linarith only [A]
  have row113:(-3/16:ℝ)*(y 0) + (-43/240:ℝ)*(y 1) + (-41/240:ℝ)*(y 2) + (-13/80:ℝ)*(y 3) + (-37/240:ℝ)*(y 4) + (-7/48:ℝ)*(y 5) + (-11/80:ℝ)*(y 6) + (-31/240:ℝ)*(y 7) + (-29/240:ℝ)*(y 8) + (-9/80:ℝ)*(y 9) + (-5/48:ℝ)*(y 10) + (-23/240:ℝ)*(y 11) + (-7/80:ℝ)*(y 12) + (-19/240:ℝ)*(y 13) + (-17/240:ℝ)*(y 14) + (-1/16:ℝ)*(y 15) + (g 2)≤0:=by
    have A:=averaged_G_le_V M 2
    change g 2≤v 2 at A
    rw [v2] at A
    linarith only [A]
  have row115:(-3/8:ℝ)*(y 0) + (-41/120:ℝ)*(y 1) + (-521/1680:ℝ)*(y 2) + (-157/560:ℝ)*(y 3) + (-53/210:ℝ)*(y 4) + (-19/84:ℝ)*(y 5) + (-113/560:ℝ)*(y 6) + (-43/240:ℝ)*(y 7) + (-19/120:ℝ)*(y 8) + (-39/280:ℝ)*(y 9) + (-41/336:ℝ)*(y 10) + (-179/1680:ℝ)*(y 11) + (-13/140:ℝ)*(y 12) + (-17/210:ℝ)*(y 13) + (-17/240:ℝ)*(y 14) + (-1/16:ℝ)*(y 15) + (g 3)≤0:=by
    have A:=averaged_G_le_V M 3
    change g 3≤v 3 at A
    rw [v3] at A
    linarith only [A]
  have row116:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 4)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 4 (by decide) (by simp)
    change g 4≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row117:(-5/8:ℝ)*(y 0) + (-13/24:ℝ)*(y 1) + (-157/336:ℝ)*(y 2) + (-2921/7280:ℝ)*(y 3) + (-1873/5460:ℝ)*(y 4) + (-319/1092:ℝ)*(y 5) + (-361/1456:ℝ)*(y 6) + (-131/624:ℝ)*(y 7) + (-277/1560:ℝ)*(y 8) + (-547/3640:ℝ)*(y 9) + (-557/4368:ℝ)*(y 10) + (-475/4368:ℝ)*(y 11) + (-17/182:ℝ)*(y 12) + (-17/210:ℝ)*(y 13) + (-17/240:ℝ)*(y 14) + (-1/16:ℝ)*(y 15) + (g 4)≤0:=by
    have A:=averaged_G_le_V M 4
    change g 4≤v 4 at A
    rw [v4] at A
    linarith only [A]
  have row118:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 5)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 5 (by decide) (by simp)
    change g 5≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row120:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 6)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 6 (by decide) (by simp)
    change g 6≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row122:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 7)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 7 (by decide) (by simp)
    change g 7≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row124:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 8)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 8 (by decide) (by simp)
    change g 8≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row126:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 9)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 9 (by decide) (by simp)
    change g 9≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row128:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 10)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 10 (by decide) (by simp)
    change g 10≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row130:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 11)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 11 (by decide) (by simp)
    change g 11≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row132:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 12)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 12 (by decide) (by simp)
    change g 12≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row134:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 13)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 13 (by decide) (by simp)
    change g 13≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row136:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 14)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 14 (by decide) (by simp)
    change g 14≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row138:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 15)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 15 (by decide) (by simp)
    change g 15≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row140:(-1/16:ℝ)*(x 0) + (-1/16:ℝ)*(x 1) + (-1/16:ℝ)*(x 2) + (-1/16:ℝ)*(x 3) + (-1/16:ℝ)*(x 4) + (-1/16:ℝ)*(x 5) + (-1/16:ℝ)*(x 6) + (-1/16:ℝ)*(x 7) + (-1/16:ℝ)*(x 8) + (-1/16:ℝ)*(x 9) + (-1/16:ℝ)*(x 10) + (-1/16:ℝ)*(x 11) + (-1/16:ℝ)*(x 12) + (-1/16:ℝ)*(x 13) + (-1/16:ℝ)*(x 14) + (-1/16:ℝ)*(x 15) + (g 16)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 16 (by decide) (by simp)
    change g 16≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have cert:=avg_active_16_dual B (F B) (F 0) x y g row1 row3 row6 row10 row14 row17 row21 row24 row28 row31 row35 row38 row42 row45 row50 row52 row57 row59 row65 row66 row71 row73 row78 row80 row85 row87 row92 row93 row94 row99 row101 row106 row108 row111 row113 row115 row116 row117 row118 row120 row122 row124 row126 row128 row130 row132 row134 row136 row138 row140
  have E:=averaged_E_sum M muB 16 (by simp)
  have D:=averaged_D_sum M hF muB bounds 16 (by simp)
  have eFull:subsetAvg (univ:Finset (Fin 16)) 16 (subsetE M)=subsetE M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 16)) (subsetE M)
  have dFull:subsetAvg (univ:Finset (Fin 16)) 16 (subsetD M)=subsetD M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 16)) (subsetD M)
  rw [eFull] at E
  rw [dFull] at D
  change subsetE M univ=∑ j∈range 16,v (j+1) at E
  change subsetD M univ=∑ j∈range 16,g (j+1) at D
  simp only [sum_range_succ,sum_range_zero,zero_add] at E D
  rw [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16] at E
  unfold subsetE base at E
  unfold subsetD at D
  norm_num at E D
  linarith only [E,D,cert]

#print axioms avg_active_16_dual
#print axioms average_exact_active_16_sorted
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

theorem active_16_exact_bound (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)(card:S.card=16)
    (active:∀ i∈S,B≤F (c i)):
    3597*M.RB S≤3655*M.HB S:=by
  obtain ⟨v,hv,sort⟩:=descending_enumeration c 16 S card
  have vu:(univ:Finset (Fin 16)).map v⊆U:=by rw [hv]; exact hs
  let Q:=restrictRecurrences M v vu
  have vb:∀ i∈(univ:Finset (Fin 16)),((c∘v) i:ℝ)≤B:=by
    intro i hi
    apply bounds (v i);apply hs
    rw [←hv];exact mem_map.mpr ⟨i,hi,rfl⟩
  have va:∀ i:Fin 16, B≤F ((c∘v) i):=by
    intro i;apply active (v i);rw [←hv];exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have H:=average_exact_active_16_sorted Q hF muB vb va sort
  change 3597*M.RB (univ.map v)≤3655*M.HB (univ.map v) at H
  rwa [hv] at H

theorem active_16_pruned_bound (M:Recurrences F c B U)(hF:StageShape F)
    (B0:0≤B)(bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)
    (card:(activeSet F B c S).card=16):
    3597*M.RB S≤3655*M.HB S:=by
  rcases le_or_gt B (F 0) with h|h
  · have E:=high_mean_full_eq M hF h bounds S hs
    have H:=B0.trans (hb_ge M hF S hs)
    linarith only [E,H]
  · have R:=rb_eq_prune M hF S hs
    have H:=hb_ge_prune M hF bounds S hs
    have A:=active_16_exact_bound M hF h.le bounds (activeSet F B c S) ((active_subset S).trans hs) card
      (fun i hi=>(active_mem S i).mp hi |>.2)
    linarith only [R,H,A]

theorem actual_integrable_16_active {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x→(c i:ℝ)≤(c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let G:=oneRandomStages F c x
    (activeSet F B c U).card=16 → 3597*revealedOrder G≤3655*hiddenOrder G:=by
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
  have H:=active_16_pruned_bound Q shape (NNReal.coe_nonneg _) ub U Subset.rfl card
  change 3597*revTest G id (insert b (insert x U))≤3655*hidSet G (insert b (insert x U)) at H
  have E:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by
    ext i; simp [U];tauto
  rw [E] at H
  change 3597*revealedOrder G≤3655*hiddenOrder G
  simpa [revTest,hidSet,revealedOrder,hiddenOrder] using H

#print axioms active_16_exact_bound
#print axioms active_16_pruned_bound
#print axioms actual_integrable_16_active


end
end HeterogeneousSure
end OrderValue
