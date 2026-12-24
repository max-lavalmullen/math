import MathProofs.OrderValueActiveCounts.AverageActiveRecurrences
import MathProofs.OrderValueActiveCounts.SortedRecurrences
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0

/-- Rational finite-dimensional dual; abstract variables avoid
unfolding the stopping recurrences in the algebraic proof. -/
theorem avg_active_13_dual (B C μ:ℝ)(x y:Fin 13→ℝ)(g:ℕ→ℝ)
    (row0:-1*μ + (x 0) + (y 0)≤0)
    (row6:-1*(y 0) + (y 1)≤0)
    (row7:-1*μ + (x 1) + (y 1)≤0)
    (row10:-1*C + 3*(x 1) + 2*(y 1)≤0)
    (row13:-1*(y 1) + (y 2)≤0)
    (row17:-1*C + 3*(x 2) + 2*(y 2)≤0)
    (row20:-1*(y 2) + (y 3)≤0)
    (row24:-1*C + 3*(x 3) + 2*(y 3)≤0)
    (row28:-1*μ + (x 4) + (y 4)≤0)
    (row31:-1*C + 3*(x 4) + 2*(y 4)≤0)
    (row35:-1*μ + (x 5) + (y 5)≤0)
    (row38:-1*C + 3*(x 5) + 2*(y 5)≤0)
    (row42:-1*μ + (x 6) + (y 6)≤0)
    (row44:-1*B + 2*(x 6) + (y 6)≤0)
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
    (row86:-1*B + 2*(x 12) + (y 12)≤0)
    (row90:(-1/13:ℝ)*(y 0) + (-1/13:ℝ)*(y 1) + (-1/13:ℝ)*(y 2) + (-1/13:ℝ)*(y 3) + (-1/13:ℝ)*(y 4) + (-1/13:ℝ)*(y 5) + (-1/13:ℝ)*(y 6) + (-1/13:ℝ)*(y 7) + (-1/13:ℝ)*(y 8) + (-1/13:ℝ)*(y 9) + (-1/13:ℝ)*(y 10) + (-1/13:ℝ)*(y 11) + (-1/13:ℝ)*(y 12) + (g 1)≤0)
    (row92:(-3/13:ℝ)*(y 0) + (-17/78:ℝ)*(y 1) + (-8/39:ℝ)*(y 2) + (-5/26:ℝ)*(y 3) + (-7/39:ℝ)*(y 4) + (-1/6:ℝ)*(y 5) + (-2/13:ℝ)*(y 6) + (-11/78:ℝ)*(y 7) + (-5/39:ℝ)*(y 8) + (-3/26:ℝ)*(y 9) + (-4/39:ℝ)*(y 10) + (-7/78:ℝ)*(y 11) + (-1/13:ℝ)*(y 12) + (g 2)≤0)
    (row94:(-6/13:ℝ)*(y 0) + (-16/39:ℝ)*(y 1) + (-311/858:ℝ)*(y 2) + (-7/22:ℝ)*(y 3) + (-119/429:ℝ)*(y 4) + (-103/429:ℝ)*(y 5) + (-59/286:ℝ)*(y 6) + (-151/858:ℝ)*(y 7) + (-64/429:ℝ)*(y 8) + (-18/143:ℝ)*(y 9) + (-7/66:ℝ)*(y 10) + (-7/78:ℝ)*(y 11) + (-1/13:ℝ)*(y 12) + (g 3)≤0)
    (row95:(-1/13:ℝ)*(x 0) + (-1/13:ℝ)*(x 1) + (-1/13:ℝ)*(x 2) + (-1/13:ℝ)*(x 3) + (-1/13:ℝ)*(x 4) + (-1/13:ℝ)*(x 5) + (-1/13:ℝ)*(x 6) + (-1/13:ℝ)*(x 7) + (-1/13:ℝ)*(x 8) + (-1/13:ℝ)*(x 9) + (-1/13:ℝ)*(x 10) + (-1/13:ℝ)*(x 11) + (-1/13:ℝ)*(x 12) + (g 4)≤0)
    (row96:(-10/13:ℝ)*(y 0) + (-25/39:ℝ)*(y 1) + (-35/66:ℝ)*(y 2) + (-623/1430:ℝ)*(y 3) + (-763/2145:ℝ)*(y 4) + (-124/429:ℝ)*(y 5) + (-67/286:ℝ)*(y 6) + (-163/858:ℝ)*(y 7) + (-332/2145:ℝ)*(y 8) + (-7/55:ℝ)*(y 9) + (-7/66:ℝ)*(y 10) + (-7/78:ℝ)*(y 11) + (-1/13:ℝ)*(y 12) + (g 4)≤0)
    (row97:(-1/13:ℝ)*(x 0) + (-1/13:ℝ)*(x 1) + (-1/13:ℝ)*(x 2) + (-1/13:ℝ)*(x 3) + (-1/13:ℝ)*(x 4) + (-1/13:ℝ)*(x 5) + (-1/13:ℝ)*(x 6) + (-1/13:ℝ)*(x 7) + (-1/13:ℝ)*(x 8) + (-1/13:ℝ)*(x 9) + (-1/13:ℝ)*(x 10) + (-1/13:ℝ)*(x 11) + (-1/13:ℝ)*(x 12) + (g 5)≤0)
    (row99:(-1/13:ℝ)*(x 0) + (-1/13:ℝ)*(x 1) + (-1/13:ℝ)*(x 2) + (-1/13:ℝ)*(x 3) + (-1/13:ℝ)*(x 4) + (-1/13:ℝ)*(x 5) + (-1/13:ℝ)*(x 6) + (-1/13:ℝ)*(x 7) + (-1/13:ℝ)*(x 8) + (-1/13:ℝ)*(x 9) + (-1/13:ℝ)*(x 10) + (-1/13:ℝ)*(x 11) + (-1/13:ℝ)*(x 12) + (g 6)≤0)
    (row101:(-1/13:ℝ)*(x 0) + (-1/13:ℝ)*(x 1) + (-1/13:ℝ)*(x 2) + (-1/13:ℝ)*(x 3) + (-1/13:ℝ)*(x 4) + (-1/13:ℝ)*(x 5) + (-1/13:ℝ)*(x 6) + (-1/13:ℝ)*(x 7) + (-1/13:ℝ)*(x 8) + (-1/13:ℝ)*(x 9) + (-1/13:ℝ)*(x 10) + (-1/13:ℝ)*(x 11) + (-1/13:ℝ)*(x 12) + (g 7)≤0)
    (row103:(-1/13:ℝ)*(x 0) + (-1/13:ℝ)*(x 1) + (-1/13:ℝ)*(x 2) + (-1/13:ℝ)*(x 3) + (-1/13:ℝ)*(x 4) + (-1/13:ℝ)*(x 5) + (-1/13:ℝ)*(x 6) + (-1/13:ℝ)*(x 7) + (-1/13:ℝ)*(x 8) + (-1/13:ℝ)*(x 9) + (-1/13:ℝ)*(x 10) + (-1/13:ℝ)*(x 11) + (-1/13:ℝ)*(x 12) + (g 8)≤0)
    (row105:(-1/13:ℝ)*(x 0) + (-1/13:ℝ)*(x 1) + (-1/13:ℝ)*(x 2) + (-1/13:ℝ)*(x 3) + (-1/13:ℝ)*(x 4) + (-1/13:ℝ)*(x 5) + (-1/13:ℝ)*(x 6) + (-1/13:ℝ)*(x 7) + (-1/13:ℝ)*(x 8) + (-1/13:ℝ)*(x 9) + (-1/13:ℝ)*(x 10) + (-1/13:ℝ)*(x 11) + (-1/13:ℝ)*(x 12) + (g 9)≤0)
    (row107:(-1/13:ℝ)*(x 0) + (-1/13:ℝ)*(x 1) + (-1/13:ℝ)*(x 2) + (-1/13:ℝ)*(x 3) + (-1/13:ℝ)*(x 4) + (-1/13:ℝ)*(x 5) + (-1/13:ℝ)*(x 6) + (-1/13:ℝ)*(x 7) + (-1/13:ℝ)*(x 8) + (-1/13:ℝ)*(x 9) + (-1/13:ℝ)*(x 10) + (-1/13:ℝ)*(x 11) + (-1/13:ℝ)*(x 12) + (g 10)≤0)
    (row109:(-1/13:ℝ)*(x 0) + (-1/13:ℝ)*(x 1) + (-1/13:ℝ)*(x 2) + (-1/13:ℝ)*(x 3) + (-1/13:ℝ)*(x 4) + (-1/13:ℝ)*(x 5) + (-1/13:ℝ)*(x 6) + (-1/13:ℝ)*(x 7) + (-1/13:ℝ)*(x 8) + (-1/13:ℝ)*(x 9) + (-1/13:ℝ)*(x 10) + (-1/13:ℝ)*(x 11) + (-1/13:ℝ)*(x 12) + (g 11)≤0)
    (row111:(-1/13:ℝ)*(x 0) + (-1/13:ℝ)*(x 1) + (-1/13:ℝ)*(x 2) + (-1/13:ℝ)*(x 3) + (-1/13:ℝ)*(x 4) + (-1/13:ℝ)*(x 5) + (-1/13:ℝ)*(x 6) + (-1/13:ℝ)*(x 7) + (-1/13:ℝ)*(x 8) + (-1/13:ℝ)*(x 9) + (-1/13:ℝ)*(x 10) + (-1/13:ℝ)*(x 11) + (-1/13:ℝ)*(x 12) + (g 12)≤0)
    (row113:(-1/13:ℝ)*(x 0) + (-1/13:ℝ)*(x 1) + (-1/13:ℝ)*(x 2) + (-1/13:ℝ)*(x 3) + (-1/13:ℝ)*(x 4) + (-1/13:ℝ)*(x 5) + (-1/13:ℝ)*(x 6) + (-1/13:ℝ)*(x 7) + (-1/13:ℝ)*(x 8) + (-1/13:ℝ)*(x 9) + (-1/13:ℝ)*(x 10) + (-1/13:ℝ)*(x 11) + (-1/13:ℝ)*(x 12) + (g 13)≤0)
    : (-23/2506:ℝ)*B + (-23/2506:ℝ)*C + (-23/7518:ℝ)*(y 0) + (-23/15036:ℝ)*(y 1) + (-23/25060:ℝ)*(y 2) + (-23/37590:ℝ)*(y 3) + (-23/52626:ℝ)*(y 4) + (-23/70168:ℝ)*(y 5) + (-23/90216:ℝ)*(y 6) + (-23/112770:ℝ)*(y 7) + (-23/137830:ℝ)*(y 8) + (-23/165396:ℝ)*(y 9) + (-23/195468:ℝ)*(y 10) + (-23/228046:ℝ)*(y 11) + (-23/263130:ℝ)*(y 12) + (1/210:ℝ)*(g 1) + (1/210:ℝ)*(g 2) + (1/210:ℝ)*(g 3) + (1/210:ℝ)*(g 4) + (1/210:ℝ)*(g 5) + (1/210:ℝ)*(g 6) + (1/210:ℝ)*(g 7) + (1/210:ℝ)*(g 8) + (1/210:ℝ)*(g 9) + (1/210:ℝ)*(g 10) + (1/210:ℝ)*(g 11) + (1/210:ℝ)*(g 12) + (1/210:ℝ)*(g 13)≤0:=by
    linear_combination (115/32578:ℝ)*row0 + (2/1253:ℝ)*row6 + (309/358358:ℝ)*row7 + (478/537537:ℝ)*row10 + (233/179179:ℝ)*row13 + (115/97734:ℝ)*row17 + (899/1535820:ℝ)*row20 + (115/97734:ℝ)*row24 + (2759/2508506:ℝ)*row28 + (1016/1254253:ℝ)*row31 + (3671/10034024:ℝ)*row35 + (10583/10034024:ℝ)*row38 + (409/37627590:ℝ)*row42 + (18897/50170120:ℝ)*row44 + (208141/225765540:ℝ)*row45 + (11381/21501480:ℝ)*row50 + (709/708840:ℝ)*row52 + (1373/767910:ℝ)*row56 + (4682/2687685:ℝ)*row57 + (37/32578:ℝ)*row64 + (1/1253:ℝ)*row66 + (285/204776:ℝ)*row71 + (3065/4300296:ℝ)*row73 + (1475/912184:ℝ)*row78 + (1745/2736552:ℝ)*row80 + (283/228046:ℝ)*row85 + (261/228046:ℝ)*row86 + (1/210:ℝ)*row90 + (1/210:ℝ)*row92 + (1/210:ℝ)*row94 + (19/6265:ℝ)*row95 + (13/7518:ℝ)*row96 + (1/210:ℝ)*row97 + (1/210:ℝ)*row99 + (1/210:ℝ)*row101 + (1/210:ℝ)*row103 + (1/210:ℝ)*row105 + (1/210:ℝ)*row107 + (1/210:ℝ)*row109 + (1/210:ℝ)*row111 + (1/210:ℝ)*row113

/-- Same sharp bound from subset-cardinality averages. -/
theorem average_exact_active_13_sorted {F:ℝ→ℝ}{c:Fin 13→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 13)),(c i:ℝ)≤B)
    (act:∀ i:Fin 13, B≤F (c i))(sorted:Antitone c):
    1230*M.RB univ≤1253*M.HB univ:=by
  let x:Fin 13→ℝ:=fun i=>deficit F B (c i)
  let y:Fin 13→ℝ:=fun i=>surplus F B (c i)
  let g:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetG M)
  let v:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetV M)
  have v0:v 0=0:=by
    simp [v,subsetAvg_zero,subsetV_empty M muB]
  have enum:(univ:Finset (Fin 13))=({0,1,2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13)):=by decide
  have w1:subsetAvg (univ:Finset (Fin 13)) 1 (fun T=>F (top c T)-B)=(1/13:ℝ)*(y 0) + (1/13:ℝ)*(y 1) + (1/13:ℝ)*(y 2) + (1/13:ℝ)*(y 3) + (1/13:ℝ)*(y 4) + (1/13:ℝ)*(y 5) + (1/13:ℝ)*(y 6) + (1/13:ℝ)*(y 7) + (1/13:ℝ)*(y 8) + (1/13:ℝ)*(y 9) + (1/13:ℝ)*(y 10) + (1/13:ℝ)*(y 11) + (1/13:ℝ)*(y 12):=by
    rw [averaged_rank_max c sorted F B 0]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 13)∉({1,2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (1:Fin 13)∉({2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (2:Fin 13)∉({3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (3:Fin 13)∉({4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (4:Fin 13)∉({5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (5:Fin 13)∉({6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (6:Fin 13)∉({7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (7:Fin 13)∉({8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (8:Fin 13)∉({9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (9:Fin 13)∉({10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (10:Fin 13)∉({11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (11:Fin 13)∉({12}:Finset (Fin 13))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v1:v 1=(1/13:ℝ)*(y 0) + (1/13:ℝ)*(y 1) + (1/13:ℝ)*(y 2) + (1/13:ℝ)*(y 3) + (1/13:ℝ)*(y 4) + (1/13:ℝ)*(y 5) + (1/13:ℝ)*(y 6) + (1/13:ℝ)*(y 7) + (1/13:ℝ)*(y 8) + (1/13:ℝ)*(y 9) + (1/13:ℝ)*(y 10) + (1/13:ℝ)*(y 11) + (1/13:ℝ)*(y 12):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 0 (by simp)
    change v 1=subsetAvg univ 1 (fun T=>F (top c T)-B)+v 0 at H
    linarith only [H,w1,v0]
  have w2:subsetAvg (univ:Finset (Fin 13)) 2 (fun T=>F (top c T)-B)=(2/13:ℝ)*(y 0) + (11/78:ℝ)*(y 1) + (5/39:ℝ)*(y 2) + (3/26:ℝ)*(y 3) + (4/39:ℝ)*(y 4) + (7/78:ℝ)*(y 5) + (1/13:ℝ)*(y 6) + (5/78:ℝ)*(y 7) + (2/39:ℝ)*(y 8) + (1/26:ℝ)*(y 9) + (1/39:ℝ)*(y 10) + (1/78:ℝ)*(y 11):=by
    rw [averaged_rank_max c sorted F B 1]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 13)∉({1,2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (1:Fin 13)∉({2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (2:Fin 13)∉({3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (3:Fin 13)∉({4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (4:Fin 13)∉({5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (5:Fin 13)∉({6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (6:Fin 13)∉({7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (7:Fin 13)∉({8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (8:Fin 13)∉({9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (9:Fin 13)∉({10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (10:Fin 13)∉({11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (11:Fin 13)∉({12}:Finset (Fin 13))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v2:v 2=(3/13:ℝ)*(y 0) + (17/78:ℝ)*(y 1) + (8/39:ℝ)*(y 2) + (5/26:ℝ)*(y 3) + (7/39:ℝ)*(y 4) + (1/6:ℝ)*(y 5) + (2/13:ℝ)*(y 6) + (11/78:ℝ)*(y 7) + (5/39:ℝ)*(y 8) + (3/26:ℝ)*(y 9) + (4/39:ℝ)*(y 10) + (7/78:ℝ)*(y 11) + (1/13:ℝ)*(y 12):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 1 (by simp)
    change v 2=subsetAvg univ 2 (fun T=>F (top c T)-B)+v 1 at H
    linarith only [H,w2,v1]
  have w3:subsetAvg (univ:Finset (Fin 13)) 3 (fun T=>F (top c T)-B)=(3/13:ℝ)*(y 0) + (5/26:ℝ)*(y 1) + (45/286:ℝ)*(y 2) + (18/143:ℝ)*(y 3) + (14/143:ℝ)*(y 4) + (21/286:ℝ)*(y 5) + (15/286:ℝ)*(y 6) + (5/143:ℝ)*(y 7) + (3/143:ℝ)*(y 8) + (3/286:ℝ)*(y 9) + (1/286:ℝ)*(y 10):=by
    rw [averaged_rank_max c sorted F B 2]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 13)∉({1,2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (1:Fin 13)∉({2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (2:Fin 13)∉({3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (3:Fin 13)∉({4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (4:Fin 13)∉({5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (5:Fin 13)∉({6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (6:Fin 13)∉({7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (7:Fin 13)∉({8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (8:Fin 13)∉({9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (9:Fin 13)∉({10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (10:Fin 13)∉({11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (11:Fin 13)∉({12}:Finset (Fin 13))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v3:v 3=(6/13:ℝ)*(y 0) + (16/39:ℝ)*(y 1) + (311/858:ℝ)*(y 2) + (7/22:ℝ)*(y 3) + (119/429:ℝ)*(y 4) + (103/429:ℝ)*(y 5) + (59/286:ℝ)*(y 6) + (151/858:ℝ)*(y 7) + (64/429:ℝ)*(y 8) + (18/143:ℝ)*(y 9) + (7/66:ℝ)*(y 10) + (7/78:ℝ)*(y 11) + (1/13:ℝ)*(y 12):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 2 (by simp)
    change v 3=subsetAvg univ 3 (fun T=>F (top c T)-B)+v 2 at H
    linarith only [H,w3,v2]
  have w4:subsetAvg (univ:Finset (Fin 13)) 4 (fun T=>F (top c T)-B)=(4/13:ℝ)*(y 0) + (3/13:ℝ)*(y 1) + (24/143:ℝ)*(y 2) + (84/715:ℝ)*(y 3) + (56/715:ℝ)*(y 4) + (7/143:ℝ)*(y 5) + (4/143:ℝ)*(y 6) + (2/143:ℝ)*(y 7) + (4/715:ℝ)*(y 8) + (1/715:ℝ)*(y 9):=by
    rw [averaged_rank_max c sorted F B 3]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 13)∉({1,2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (1:Fin 13)∉({2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (2:Fin 13)∉({3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (3:Fin 13)∉({4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (4:Fin 13)∉({5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (5:Fin 13)∉({6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (6:Fin 13)∉({7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (7:Fin 13)∉({8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (8:Fin 13)∉({9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (9:Fin 13)∉({10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (10:Fin 13)∉({11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (11:Fin 13)∉({12}:Finset (Fin 13))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v4:v 4=(10/13:ℝ)*(y 0) + (25/39:ℝ)*(y 1) + (35/66:ℝ)*(y 2) + (623/1430:ℝ)*(y 3) + (763/2145:ℝ)*(y 4) + (124/429:ℝ)*(y 5) + (67/286:ℝ)*(y 6) + (163/858:ℝ)*(y 7) + (332/2145:ℝ)*(y 8) + (7/55:ℝ)*(y 9) + (7/66:ℝ)*(y 10) + (7/78:ℝ)*(y 11) + (1/13:ℝ)*(y 12):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 3 (by simp)
    change v 4=subsetAvg univ 4 (fun T=>F (top c T)-B)+v 3 at H
    linarith only [H,w4,v3]
  have w5:subsetAvg (univ:Finset (Fin 13)) 5 (fun T=>F (top c T)-B)=(5/13:ℝ)*(y 0) + (10/39:ℝ)*(y 1) + (70/429:ℝ)*(y 2) + (14/143:ℝ)*(y 3) + (70/1287:ℝ)*(y 4) + (35/1287:ℝ)*(y 5) + (5/429:ℝ)*(y 6) + (5/1287:ℝ)*(y 7) + (1/1287:ℝ)*(y 8):=by
    rw [averaged_rank_max c sorted F B 4]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 13)∉({1,2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (1:Fin 13)∉({2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (2:Fin 13)∉({3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (3:Fin 13)∉({4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (4:Fin 13)∉({5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (5:Fin 13)∉({6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (6:Fin 13)∉({7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (7:Fin 13)∉({8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (8:Fin 13)∉({9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (9:Fin 13)∉({10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (10:Fin 13)∉({11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (11:Fin 13)∉({12}:Finset (Fin 13))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v5:v 5=(15/13:ℝ)*(y 0) + (35/39:ℝ)*(y 1) + (595/858:ℝ)*(y 2) + (763/1430:ℝ)*(y 3) + (203/495:ℝ)*(y 4) + (37/117:ℝ)*(y 5) + (211/858:ℝ)*(y 6) + (499/2574:ℝ)*(y 7) + (7/45:ℝ)*(y 8) + (7/55:ℝ)*(y 9) + (7/66:ℝ)*(y 10) + (7/78:ℝ)*(y 11) + (1/13:ℝ)*(y 12):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 4 (by simp)
    change v 5=subsetAvg univ 5 (fun T=>F (top c T)-B)+v 4 at H
    linarith only [H,w5,v4]
  have w6:subsetAvg (univ:Finset (Fin 13)) 6 (fun T=>F (top c T)-B)=(6/13:ℝ)*(y 0) + (7/26:ℝ)*(y 1) + (21/143:ℝ)*(y 2) + (21/286:ℝ)*(y 3) + (14/429:ℝ)*(y 4) + (7/572:ℝ)*(y 5) + (1/286:ℝ)*(y 6) + (1/1716:ℝ)*(y 7):=by
    rw [averaged_rank_max c sorted F B 5]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 13)∉({1,2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (1:Fin 13)∉({2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (2:Fin 13)∉({3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (3:Fin 13)∉({4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (4:Fin 13)∉({5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (5:Fin 13)∉({6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (6:Fin 13)∉({7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (7:Fin 13)∉({8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (8:Fin 13)∉({9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (9:Fin 13)∉({10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (10:Fin 13)∉({11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (11:Fin 13)∉({12}:Finset (Fin 13))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v6:v 6=(21/13:ℝ)*(y 0) + (7/6:ℝ)*(y 1) + (721/858:ℝ)*(y 2) + (434/715:ℝ)*(y 3) + (259/585:ℝ)*(y 4) + (1691/5148:ℝ)*(y 5) + (107/429:ℝ)*(y 6) + (7/36:ℝ)*(y 7) + (7/45:ℝ)*(y 8) + (7/55:ℝ)*(y 9) + (7/66:ℝ)*(y 10) + (7/78:ℝ)*(y 11) + (1/13:ℝ)*(y 12):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 5 (by simp)
    change v 6=subsetAvg univ 6 (fun T=>F (top c T)-B)+v 5 at H
    linarith only [H,w6,v5]
  have w7:subsetAvg (univ:Finset (Fin 13)) 7 (fun T=>F (top c T)-B)=(7/13:ℝ)*(y 0) + (7/26:ℝ)*(y 1) + (35/286:ℝ)*(y 2) + (7/143:ℝ)*(y 3) + (7/429:ℝ)*(y 4) + (7/1716:ℝ)*(y 5) + (1/1716:ℝ)*(y 6):=by
    rw [averaged_rank_max c sorted F B 6]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 13)∉({1,2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (1:Fin 13)∉({2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (2:Fin 13)∉({3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (3:Fin 13)∉({4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (4:Fin 13)∉({5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (5:Fin 13)∉({6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (6:Fin 13)∉({7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (7:Fin 13)∉({8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (8:Fin 13)∉({9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (9:Fin 13)∉({10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (10:Fin 13)∉({11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (11:Fin 13)∉({12}:Finset (Fin 13))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v7:v 7=(28/13:ℝ)*(y 0) + (56/39:ℝ)*(y 1) + (413/429:ℝ)*(y 2) + (469/715:ℝ)*(y 3) + (2954/6435:ℝ)*(y 4) + (428/1287:ℝ)*(y 5) + (1/4:ℝ)*(y 6) + (7/36:ℝ)*(y 7) + (7/45:ℝ)*(y 8) + (7/55:ℝ)*(y 9) + (7/66:ℝ)*(y 10) + (7/78:ℝ)*(y 11) + (1/13:ℝ)*(y 12):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 6 (by simp)
    change v 7=subsetAvg univ 7 (fun T=>F (top c T)-B)+v 6 at H
    linarith only [H,w7,v6]
  have w8:subsetAvg (univ:Finset (Fin 13)) 8 (fun T=>F (top c T)-B)=(8/13:ℝ)*(y 0) + (10/39:ℝ)*(y 1) + (40/429:ℝ)*(y 2) + (4/143:ℝ)*(y 3) + (8/1287:ℝ)*(y 4) + (1/1287:ℝ)*(y 5):=by
    rw [averaged_rank_max c sorted F B 7]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 13)∉({1,2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (1:Fin 13)∉({2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (2:Fin 13)∉({3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (3:Fin 13)∉({4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (4:Fin 13)∉({5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (5:Fin 13)∉({6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (6:Fin 13)∉({7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (7:Fin 13)∉({8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (8:Fin 13)∉({9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (9:Fin 13)∉({10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (10:Fin 13)∉({11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (11:Fin 13)∉({12}:Finset (Fin 13))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v8:v 8=(36/13:ℝ)*(y 0) + (22/13:ℝ)*(y 1) + (151/143:ℝ)*(y 2) + (489/715:ℝ)*(y 3) + (998/2145:ℝ)*(y 4) + (1/3:ℝ)*(y 5) + (1/4:ℝ)*(y 6) + (7/36:ℝ)*(y 7) + (7/45:ℝ)*(y 8) + (7/55:ℝ)*(y 9) + (7/66:ℝ)*(y 10) + (7/78:ℝ)*(y 11) + (1/13:ℝ)*(y 12):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 7 (by simp)
    change v 8=subsetAvg univ 8 (fun T=>F (top c T)-B)+v 7 at H
    linarith only [H,w8,v7]
  have w9:subsetAvg (univ:Finset (Fin 13)) 9 (fun T=>F (top c T)-B)=(9/13:ℝ)*(y 0) + (3/13:ℝ)*(y 1) + (9/143:ℝ)*(y 2) + (9/715:ℝ)*(y 3) + (1/715:ℝ)*(y 4):=by
    rw [averaged_rank_max c sorted F B 8]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 13)∉({1,2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (1:Fin 13)∉({2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (2:Fin 13)∉({3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (3:Fin 13)∉({4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (4:Fin 13)∉({5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (5:Fin 13)∉({6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (6:Fin 13)∉({7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (7:Fin 13)∉({8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (8:Fin 13)∉({9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (9:Fin 13)∉({10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (10:Fin 13)∉({11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (11:Fin 13)∉({12}:Finset (Fin 13))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v9:v 9=(45/13:ℝ)*(y 0) + (25/13:ℝ)*(y 1) + (160/143:ℝ)*(y 2) + (498/715:ℝ)*(y 3) + (7/15:ℝ)*(y 4) + (1/3:ℝ)*(y 5) + (1/4:ℝ)*(y 6) + (7/36:ℝ)*(y 7) + (7/45:ℝ)*(y 8) + (7/55:ℝ)*(y 9) + (7/66:ℝ)*(y 10) + (7/78:ℝ)*(y 11) + (1/13:ℝ)*(y 12):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 8 (by simp)
    change v 9=subsetAvg univ 9 (fun T=>F (top c T)-B)+v 8 at H
    linarith only [H,w9,v8]
  have w10:subsetAvg (univ:Finset (Fin 13)) 10 (fun T=>F (top c T)-B)=(10/13:ℝ)*(y 0) + (5/26:ℝ)*(y 1) + (5/143:ℝ)*(y 2) + (1/286:ℝ)*(y 3):=by
    rw [averaged_rank_max c sorted F B 9]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 13)∉({1,2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (1:Fin 13)∉({2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (2:Fin 13)∉({3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (3:Fin 13)∉({4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (4:Fin 13)∉({5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (5:Fin 13)∉({6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (6:Fin 13)∉({7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (7:Fin 13)∉({8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (8:Fin 13)∉({9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (9:Fin 13)∉({10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (10:Fin 13)∉({11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (11:Fin 13)∉({12}:Finset (Fin 13))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v10:v 10=(55/13:ℝ)*(y 0) + (55/26:ℝ)*(y 1) + (15/13:ℝ)*(y 2) + (7/10:ℝ)*(y 3) + (7/15:ℝ)*(y 4) + (1/3:ℝ)*(y 5) + (1/4:ℝ)*(y 6) + (7/36:ℝ)*(y 7) + (7/45:ℝ)*(y 8) + (7/55:ℝ)*(y 9) + (7/66:ℝ)*(y 10) + (7/78:ℝ)*(y 11) + (1/13:ℝ)*(y 12):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 9 (by simp)
    change v 10=subsetAvg univ 10 (fun T=>F (top c T)-B)+v 9 at H
    linarith only [H,w10,v9]
  have w11:subsetAvg (univ:Finset (Fin 13)) 11 (fun T=>F (top c T)-B)=(11/13:ℝ)*(y 0) + (11/78:ℝ)*(y 1) + (1/78:ℝ)*(y 2):=by
    rw [averaged_rank_max c sorted F B 10]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 13)∉({1,2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (1:Fin 13)∉({2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (2:Fin 13)∉({3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (3:Fin 13)∉({4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (4:Fin 13)∉({5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (5:Fin 13)∉({6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (6:Fin 13)∉({7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (7:Fin 13)∉({8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (8:Fin 13)∉({9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (9:Fin 13)∉({10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (10:Fin 13)∉({11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (11:Fin 13)∉({12}:Finset (Fin 13))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v11:v 11=(66/13:ℝ)*(y 0) + (88/39:ℝ)*(y 1) + (7/6:ℝ)*(y 2) + (7/10:ℝ)*(y 3) + (7/15:ℝ)*(y 4) + (1/3:ℝ)*(y 5) + (1/4:ℝ)*(y 6) + (7/36:ℝ)*(y 7) + (7/45:ℝ)*(y 8) + (7/55:ℝ)*(y 9) + (7/66:ℝ)*(y 10) + (7/78:ℝ)*(y 11) + (1/13:ℝ)*(y 12):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 10 (by simp)
    change v 11=subsetAvg univ 11 (fun T=>F (top c T)-B)+v 10 at H
    linarith only [H,w11,v10]
  have w12:subsetAvg (univ:Finset (Fin 13)) 12 (fun T=>F (top c T)-B)=(12/13:ℝ)*(y 0) + (1/13:ℝ)*(y 1):=by
    rw [averaged_rank_max c sorted F B 11]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 13)∉({1,2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (1:Fin 13)∉({2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (2:Fin 13)∉({3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (3:Fin 13)∉({4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (4:Fin 13)∉({5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (5:Fin 13)∉({6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (6:Fin 13)∉({7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (7:Fin 13)∉({8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (8:Fin 13)∉({9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (9:Fin 13)∉({10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (10:Fin 13)∉({11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (11:Fin 13)∉({12}:Finset (Fin 13))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v12:v 12=6*(y 0) + (7/3:ℝ)*(y 1) + (7/6:ℝ)*(y 2) + (7/10:ℝ)*(y 3) + (7/15:ℝ)*(y 4) + (1/3:ℝ)*(y 5) + (1/4:ℝ)*(y 6) + (7/36:ℝ)*(y 7) + (7/45:ℝ)*(y 8) + (7/55:ℝ)*(y 9) + (7/66:ℝ)*(y 10) + (7/78:ℝ)*(y 11) + (1/13:ℝ)*(y 12):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 11 (by simp)
    change v 12=subsetAvg univ 12 (fun T=>F (top c T)-B)+v 11 at H
    linarith only [H,w12,v11]
  have w13:subsetAvg (univ:Finset (Fin 13)) 13 (fun T=>F (top c T)-B)=(y 0):=by
    rw [averaged_rank_max c sorted F B 12]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 13)∉({1,2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (1:Fin 13)∉({2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (2:Fin 13)∉({3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (3:Fin 13)∉({4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (4:Fin 13)∉({5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (5:Fin 13)∉({6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (6:Fin 13)∉({7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (7:Fin 13)∉({8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (8:Fin 13)∉({9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (9:Fin 13)∉({10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (10:Fin 13)∉({11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (11:Fin 13)∉({12}:Finset (Fin 13))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v13:v 13=7*(y 0) + (7/3:ℝ)*(y 1) + (7/6:ℝ)*(y 2) + (7/10:ℝ)*(y 3) + (7/15:ℝ)*(y 4) + (1/3:ℝ)*(y 5) + (1/4:ℝ)*(y 6) + (7/36:ℝ)*(y 7) + (7/45:ℝ)*(y 8) + (7/55:ℝ)*(y 9) + (7/66:ℝ)*(y 10) + (7/78:ℝ)*(y 11) + (1/13:ℝ)*(y 12):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 12 (by simp)
    change v 13=subsetAvg univ 13 (fun T=>F (top c T)-B)+v 12 at H
    linarith only [H,w13,v12]
  have row0:-1*(F 0) + (x 0) + (y 0)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 0))]
  have row6:-1*(y 0) + (y 1)≤0:=by
    have Q:(c 1:ℝ)≤c 0:=by exact_mod_cast sorted (by decide : (0:Fin 13)≤1)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row7:-1*(F 0) + (x 1) + (y 1)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 1))]
  have row10:-1*(F B) + 3*(x 1) + 2*(y 1)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 1)) (bounds 1 (mem_univ _)) muB (act 1)).2.2.2]
  have row13:-1*(y 1) + (y 2)≤0:=by
    have Q:(c 2:ℝ)≤c 1:=by exact_mod_cast sorted (by decide : (1:Fin 13)≤2)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row17:-1*(F B) + 3*(x 2) + 2*(y 2)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 2)) (bounds 2 (mem_univ _)) muB (act 2)).2.2.2]
  have row20:-1*(y 2) + (y 3)≤0:=by
    have Q:(c 3:ℝ)≤c 2:=by exact_mod_cast sorted (by decide : (2:Fin 13)≤3)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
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
  have row44:-1*B + 2*(x 6) + (y 6)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 6)) (bounds 6 (mem_univ _)) muB (act 6)).2.2.1]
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
  have row86:-1*B + 2*(x 12) + (y 12)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 12)) (bounds 12 (mem_univ _)) muB (act 12)).2.2.1]
  have avgX:xAvg F B c univ=(1/13:ℝ)*(x 0) + (1/13:ℝ)*(x 1) + (1/13:ℝ)*(x 2) + (1/13:ℝ)*(x 3) + (1/13:ℝ)*(x 4) + (1/13:ℝ)*(x 5) + (1/13:ℝ)*(x 6) + (1/13:ℝ)*(x 7) + (1/13:ℝ)*(x 8) + (1/13:ℝ)*(x 9) + (1/13:ℝ)*(x 10) + (1/13:ℝ)*(x 11) + (1/13:ℝ)*(x 12):=by
    unfold xAvg average
    simp only [card_univ,Fintype.card_fin]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 13)∉({1,2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (1:Fin 13)∉({2,3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (2:Fin 13)∉({3,4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (3:Fin 13)∉({4,5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (4:Fin 13)∉({5,6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (5:Fin 13)∉({6,7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (6:Fin 13)∉({7,8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (7:Fin 13)∉({8,9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (8:Fin 13)∉({9,10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (9:Fin 13)∉({10,11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (10:Fin 13)∉({11,12}:Finset (Fin 13))),Finset.sum_insert (by decide : (11:Fin 13)∉({12}:Finset (Fin 13))),Finset.sum_singleton]
    norm_num [x] <;> ring
  have row90:(-1/13:ℝ)*(y 0) + (-1/13:ℝ)*(y 1) + (-1/13:ℝ)*(y 2) + (-1/13:ℝ)*(y 3) + (-1/13:ℝ)*(y 4) + (-1/13:ℝ)*(y 5) + (-1/13:ℝ)*(y 6) + (-1/13:ℝ)*(y 7) + (-1/13:ℝ)*(y 8) + (-1/13:ℝ)*(y 9) + (-1/13:ℝ)*(y 10) + (-1/13:ℝ)*(y 11) + (-1/13:ℝ)*(y 12) + (g 1)≤0:=by
    have A:=averaged_G_le_V M 1
    change g 1≤v 1 at A
    rw [v1] at A
    linarith only [A]
  have row92:(-3/13:ℝ)*(y 0) + (-17/78:ℝ)*(y 1) + (-8/39:ℝ)*(y 2) + (-5/26:ℝ)*(y 3) + (-7/39:ℝ)*(y 4) + (-1/6:ℝ)*(y 5) + (-2/13:ℝ)*(y 6) + (-11/78:ℝ)*(y 7) + (-5/39:ℝ)*(y 8) + (-3/26:ℝ)*(y 9) + (-4/39:ℝ)*(y 10) + (-7/78:ℝ)*(y 11) + (-1/13:ℝ)*(y 12) + (g 2)≤0:=by
    have A:=averaged_G_le_V M 2
    change g 2≤v 2 at A
    rw [v2] at A
    linarith only [A]
  have row94:(-6/13:ℝ)*(y 0) + (-16/39:ℝ)*(y 1) + (-311/858:ℝ)*(y 2) + (-7/22:ℝ)*(y 3) + (-119/429:ℝ)*(y 4) + (-103/429:ℝ)*(y 5) + (-59/286:ℝ)*(y 6) + (-151/858:ℝ)*(y 7) + (-64/429:ℝ)*(y 8) + (-18/143:ℝ)*(y 9) + (-7/66:ℝ)*(y 10) + (-7/78:ℝ)*(y 11) + (-1/13:ℝ)*(y 12) + (g 3)≤0:=by
    have A:=averaged_G_le_V M 3
    change g 3≤v 3 at A
    rw [v3] at A
    linarith only [A]
  have row95:(-1/13:ℝ)*(x 0) + (-1/13:ℝ)*(x 1) + (-1/13:ℝ)*(x 2) + (-1/13:ℝ)*(x 3) + (-1/13:ℝ)*(x 4) + (-1/13:ℝ)*(x 5) + (-1/13:ℝ)*(x 6) + (-1/13:ℝ)*(x 7) + (-1/13:ℝ)*(x 8) + (-1/13:ℝ)*(x 9) + (-1/13:ℝ)*(x 10) + (-1/13:ℝ)*(x 11) + (-1/13:ℝ)*(x 12) + (g 4)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 4 (by decide) (by simp)
    change g 4≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row96:(-10/13:ℝ)*(y 0) + (-25/39:ℝ)*(y 1) + (-35/66:ℝ)*(y 2) + (-623/1430:ℝ)*(y 3) + (-763/2145:ℝ)*(y 4) + (-124/429:ℝ)*(y 5) + (-67/286:ℝ)*(y 6) + (-163/858:ℝ)*(y 7) + (-332/2145:ℝ)*(y 8) + (-7/55:ℝ)*(y 9) + (-7/66:ℝ)*(y 10) + (-7/78:ℝ)*(y 11) + (-1/13:ℝ)*(y 12) + (g 4)≤0:=by
    have A:=averaged_G_le_V M 4
    change g 4≤v 4 at A
    rw [v4] at A
    linarith only [A]
  have row97:(-1/13:ℝ)*(x 0) + (-1/13:ℝ)*(x 1) + (-1/13:ℝ)*(x 2) + (-1/13:ℝ)*(x 3) + (-1/13:ℝ)*(x 4) + (-1/13:ℝ)*(x 5) + (-1/13:ℝ)*(x 6) + (-1/13:ℝ)*(x 7) + (-1/13:ℝ)*(x 8) + (-1/13:ℝ)*(x 9) + (-1/13:ℝ)*(x 10) + (-1/13:ℝ)*(x 11) + (-1/13:ℝ)*(x 12) + (g 5)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 5 (by decide) (by simp)
    change g 5≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row99:(-1/13:ℝ)*(x 0) + (-1/13:ℝ)*(x 1) + (-1/13:ℝ)*(x 2) + (-1/13:ℝ)*(x 3) + (-1/13:ℝ)*(x 4) + (-1/13:ℝ)*(x 5) + (-1/13:ℝ)*(x 6) + (-1/13:ℝ)*(x 7) + (-1/13:ℝ)*(x 8) + (-1/13:ℝ)*(x 9) + (-1/13:ℝ)*(x 10) + (-1/13:ℝ)*(x 11) + (-1/13:ℝ)*(x 12) + (g 6)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 6 (by decide) (by simp)
    change g 6≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row101:(-1/13:ℝ)*(x 0) + (-1/13:ℝ)*(x 1) + (-1/13:ℝ)*(x 2) + (-1/13:ℝ)*(x 3) + (-1/13:ℝ)*(x 4) + (-1/13:ℝ)*(x 5) + (-1/13:ℝ)*(x 6) + (-1/13:ℝ)*(x 7) + (-1/13:ℝ)*(x 8) + (-1/13:ℝ)*(x 9) + (-1/13:ℝ)*(x 10) + (-1/13:ℝ)*(x 11) + (-1/13:ℝ)*(x 12) + (g 7)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 7 (by decide) (by simp)
    change g 7≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row103:(-1/13:ℝ)*(x 0) + (-1/13:ℝ)*(x 1) + (-1/13:ℝ)*(x 2) + (-1/13:ℝ)*(x 3) + (-1/13:ℝ)*(x 4) + (-1/13:ℝ)*(x 5) + (-1/13:ℝ)*(x 6) + (-1/13:ℝ)*(x 7) + (-1/13:ℝ)*(x 8) + (-1/13:ℝ)*(x 9) + (-1/13:ℝ)*(x 10) + (-1/13:ℝ)*(x 11) + (-1/13:ℝ)*(x 12) + (g 8)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 8 (by decide) (by simp)
    change g 8≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row105:(-1/13:ℝ)*(x 0) + (-1/13:ℝ)*(x 1) + (-1/13:ℝ)*(x 2) + (-1/13:ℝ)*(x 3) + (-1/13:ℝ)*(x 4) + (-1/13:ℝ)*(x 5) + (-1/13:ℝ)*(x 6) + (-1/13:ℝ)*(x 7) + (-1/13:ℝ)*(x 8) + (-1/13:ℝ)*(x 9) + (-1/13:ℝ)*(x 10) + (-1/13:ℝ)*(x 11) + (-1/13:ℝ)*(x 12) + (g 9)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 9 (by decide) (by simp)
    change g 9≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row107:(-1/13:ℝ)*(x 0) + (-1/13:ℝ)*(x 1) + (-1/13:ℝ)*(x 2) + (-1/13:ℝ)*(x 3) + (-1/13:ℝ)*(x 4) + (-1/13:ℝ)*(x 5) + (-1/13:ℝ)*(x 6) + (-1/13:ℝ)*(x 7) + (-1/13:ℝ)*(x 8) + (-1/13:ℝ)*(x 9) + (-1/13:ℝ)*(x 10) + (-1/13:ℝ)*(x 11) + (-1/13:ℝ)*(x 12) + (g 10)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 10 (by decide) (by simp)
    change g 10≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row109:(-1/13:ℝ)*(x 0) + (-1/13:ℝ)*(x 1) + (-1/13:ℝ)*(x 2) + (-1/13:ℝ)*(x 3) + (-1/13:ℝ)*(x 4) + (-1/13:ℝ)*(x 5) + (-1/13:ℝ)*(x 6) + (-1/13:ℝ)*(x 7) + (-1/13:ℝ)*(x 8) + (-1/13:ℝ)*(x 9) + (-1/13:ℝ)*(x 10) + (-1/13:ℝ)*(x 11) + (-1/13:ℝ)*(x 12) + (g 11)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 11 (by decide) (by simp)
    change g 11≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row111:(-1/13:ℝ)*(x 0) + (-1/13:ℝ)*(x 1) + (-1/13:ℝ)*(x 2) + (-1/13:ℝ)*(x 3) + (-1/13:ℝ)*(x 4) + (-1/13:ℝ)*(x 5) + (-1/13:ℝ)*(x 6) + (-1/13:ℝ)*(x 7) + (-1/13:ℝ)*(x 8) + (-1/13:ℝ)*(x 9) + (-1/13:ℝ)*(x 10) + (-1/13:ℝ)*(x 11) + (-1/13:ℝ)*(x 12) + (g 12)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 12 (by decide) (by simp)
    change g 12≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row113:(-1/13:ℝ)*(x 0) + (-1/13:ℝ)*(x 1) + (-1/13:ℝ)*(x 2) + (-1/13:ℝ)*(x 3) + (-1/13:ℝ)*(x 4) + (-1/13:ℝ)*(x 5) + (-1/13:ℝ)*(x 6) + (-1/13:ℝ)*(x 7) + (-1/13:ℝ)*(x 8) + (-1/13:ℝ)*(x 9) + (-1/13:ℝ)*(x 10) + (-1/13:ℝ)*(x 11) + (-1/13:ℝ)*(x 12) + (g 13)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 13 (by decide) (by simp)
    change g 13≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have cert:=avg_active_13_dual B (F B) (F 0) x y g row0 row6 row7 row10 row13 row17 row20 row24 row28 row31 row35 row38 row42 row44 row45 row50 row52 row56 row57 row64 row66 row71 row73 row78 row80 row85 row86 row90 row92 row94 row95 row96 row97 row99 row101 row103 row105 row107 row109 row111 row113
  have E:=averaged_E_sum M muB 13 (by simp)
  have D:=averaged_D_sum M hF muB bounds 13 (by simp)
  have eFull:subsetAvg (univ:Finset (Fin 13)) 13 (subsetE M)=subsetE M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 13)) (subsetE M)
  have dFull:subsetAvg (univ:Finset (Fin 13)) 13 (subsetD M)=subsetD M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 13)) (subsetD M)
  rw [eFull] at E
  rw [dFull] at D
  change subsetE M univ=∑ j∈range 13,v (j+1) at E
  change subsetD M univ=∑ j∈range 13,g (j+1) at D
  simp only [sum_range_succ,sum_range_zero,zero_add] at E D
  rw [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13] at E
  unfold subsetE base at E
  unfold subsetD at D
  norm_num at E D
  linarith only [E,D,cert]

#print axioms avg_active_13_dual
#print axioms average_exact_active_13_sorted
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

theorem active_13_exact_bound (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)(card:S.card=13)
    (active:∀ i∈S,B≤F (c i)):
    1230*M.RB S≤1253*M.HB S:=by
  obtain ⟨v,hv,sort⟩:=descending_enumeration c 13 S card
  have vu:(univ:Finset (Fin 13)).map v⊆U:=by rw [hv]; exact hs
  let Q:=restrictRecurrences M v vu
  have vb:∀ i∈(univ:Finset (Fin 13)),((c∘v) i:ℝ)≤B:=by
    intro i hi
    apply bounds (v i);apply hs
    rw [←hv];exact mem_map.mpr ⟨i,hi,rfl⟩
  have va:∀ i:Fin 13, B≤F ((c∘v) i):=by
    intro i;apply active (v i);rw [←hv];exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have H:=average_exact_active_13_sorted Q hF muB vb va sort
  change 1230*M.RB (univ.map v)≤1253*M.HB (univ.map v) at H
  rwa [hv] at H

theorem active_13_pruned_bound (M:Recurrences F c B U)(hF:StageShape F)
    (B0:0≤B)(bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)
    (card:(activeSet F B c S).card=13):
    1230*M.RB S≤1253*M.HB S:=by
  rcases le_or_gt B (F 0) with h|h
  · have E:=high_mean_full_eq M hF h bounds S hs
    have H:=B0.trans (hb_ge M hF S hs)
    linarith only [E,H]
  · have R:=rb_eq_prune M hF S hs
    have H:=hb_ge_prune M hF bounds S hs
    have A:=active_13_exact_bound M hF h.le bounds (activeSet F B c S) ((active_subset S).trans hs) card
      (fun i hi=>(active_mem S i).mp hi |>.2)
    linarith only [R,H,A]

theorem actual_integrable_13_active {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x→(c i:ℝ)≤(c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let G:=oneRandomStages F c x
    (activeSet F B c U).card=13 → 1230*revealedOrder G≤1253*hiddenOrder G:=by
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
  have H:=active_13_pruned_bound Q shape (NNReal.coe_nonneg _) ub U Subset.rfl card
  change 1230*revTest G id (insert b (insert x U))≤1253*hidSet G (insert b (insert x U)) at H
  have E:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by
    ext i; simp [U];tauto
  rw [E] at H
  change 1230*revealedOrder G≤1253*hiddenOrder G
  simpa [revTest,hidSet,revealedOrder,hiddenOrder] using H

#print axioms active_13_exact_bound
#print axioms active_13_pruned_bound
#print axioms actual_integrable_13_active


end
end HeterogeneousSure
end OrderValue
