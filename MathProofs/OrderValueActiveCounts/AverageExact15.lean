import MathProofs.OrderValueActiveCounts.AverageActiveRecurrences
import MathProofs.OrderValueActiveCounts.SortedRecurrences
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0

/-- Rational finite-dimensional dual; abstract variables avoid
unfolding the stopping recurrences in the algebraic proof. -/
theorem avg_active_15_dual (B C μ:ℝ)(x y:Fin 15→ℝ)(g:ℕ→ℝ)
    (row0:-1*μ + (x 0) + (y 0)≤0)
    (row3:-1*C + 3*(x 0) + 2*(y 0)≤0)
    (row6:-1*(y 0) + (y 1)≤0)
    (row10:-1*C + 3*(x 1) + 2*(y 1)≤0)
    (row14:-1*μ + (x 2) + (y 2)≤0)
    (row19:(x 2) + -1*(x 3)≤0)
    (row21:-1*μ + (x 3) + (y 3)≤0)
    (row24:-1*C + 3*(x 3) + 2*(y 3)≤0)
    (row27:-1*(y 3) + (y 4)≤0)
    (row31:-1*C + 3*(x 4) + 2*(y 4)≤0)
    (row35:-1*μ + (x 5) + (y 5)≤0)
    (row38:-1*C + 3*(x 5) + 2*(y 5)≤0)
    (row42:-1*μ + (x 6) + (y 6)≤0)
    (row43:-1*B + μ + (x 6)≤0)
    (row45:-1*C + 3*(x 6) + 2*(y 6)≤0)
    (row52:-1*C + 3*(x 7) + 2*(y 7)≤0)
    (row55:-1*(y 7) + (y 8)≤0)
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
    (row99:-1*B + μ + (x 14)≤0)
    (row101:-1*C + 3*(x 14) + 2*(y 14)≤0)
    (row104:(-1/15:ℝ)*(y 0) + (-1/15:ℝ)*(y 1) + (-1/15:ℝ)*(y 2) + (-1/15:ℝ)*(y 3) + (-1/15:ℝ)*(y 4) + (-1/15:ℝ)*(y 5) + (-1/15:ℝ)*(y 6) + (-1/15:ℝ)*(y 7) + (-1/15:ℝ)*(y 8) + (-1/15:ℝ)*(y 9) + (-1/15:ℝ)*(y 10) + (-1/15:ℝ)*(y 11) + (-1/15:ℝ)*(y 12) + (-1/15:ℝ)*(y 13) + (-1/15:ℝ)*(y 14) + (g 1)≤0)
    (row106:(-1/5:ℝ)*(y 0) + (-4/21:ℝ)*(y 1) + (-19/105:ℝ)*(y 2) + (-6/35:ℝ)*(y 3) + (-17/105:ℝ)*(y 4) + (-16/105:ℝ)*(y 5) + (-1/7:ℝ)*(y 6) + (-2/15:ℝ)*(y 7) + (-13/105:ℝ)*(y 8) + (-4/35:ℝ)*(y 9) + (-11/105:ℝ)*(y 10) + (-2/21:ℝ)*(y 11) + (-3/35:ℝ)*(y 12) + (-8/105:ℝ)*(y 13) + (-1/15:ℝ)*(y 14) + (g 2)≤0)
    (row108:(-2/5:ℝ)*(y 0) + (-38/105:ℝ)*(y 1) + (-89/273:ℝ)*(y 2) + (-19/65:ℝ)*(y 3) + (-356/1365:ℝ)*(y 4) + (-316/1365:ℝ)*(y 5) + (-93/455:ℝ)*(y 6) + (-7/39:ℝ)*(y 7) + (-214/1365:ℝ)*(y 8) + (-62/455:ℝ)*(y 9) + (-23/195:ℝ)*(y 10) + (-139/1365:ℝ)*(y 11) + (-8/91:ℝ)*(y 12) + (-8/105:ℝ)*(y 13) + (-1/15:ℝ)*(y 14) + (g 3)≤0)
    (row109:(-1/15:ℝ)*(x 0) + (-1/15:ℝ)*(x 1) + (-1/15:ℝ)*(x 2) + (-1/15:ℝ)*(x 3) + (-1/15:ℝ)*(x 4) + (-1/15:ℝ)*(x 5) + (-1/15:ℝ)*(x 6) + (-1/15:ℝ)*(x 7) + (-1/15:ℝ)*(x 8) + (-1/15:ℝ)*(x 9) + (-1/15:ℝ)*(x 10) + (-1/15:ℝ)*(x 11) + (-1/15:ℝ)*(x 12) + (-1/15:ℝ)*(x 13) + (-1/15:ℝ)*(x 14) + (g 4)≤0)
    (row110:(-2/3:ℝ)*(y 0) + (-4/7:ℝ)*(y 1) + (-19/39:ℝ)*(y 2) + (-188/455:ℝ)*(y 3) + (-68/195:ℝ)*(y 4) + (-80/273:ℝ)*(y 5) + (-67/273:ℝ)*(y 6) + (-8/39:ℝ)*(y 7) + (-6/35:ℝ)*(y 8) + (-28/195:ℝ)*(y 9) + (-11/91:ℝ)*(y 10) + (-4/39:ℝ)*(y 11) + (-8/91:ℝ)*(y 12) + (-8/105:ℝ)*(y 13) + (-1/15:ℝ)*(y 14) + (g 4)≤0)
    (row111:(-1/15:ℝ)*(x 0) + (-1/15:ℝ)*(x 1) + (-1/15:ℝ)*(x 2) + (-1/15:ℝ)*(x 3) + (-1/15:ℝ)*(x 4) + (-1/15:ℝ)*(x 5) + (-1/15:ℝ)*(x 6) + (-1/15:ℝ)*(x 7) + (-1/15:ℝ)*(x 8) + (-1/15:ℝ)*(x 9) + (-1/15:ℝ)*(x 10) + (-1/15:ℝ)*(x 11) + (-1/15:ℝ)*(x 12) + (-1/15:ℝ)*(x 13) + (-1/15:ℝ)*(x 14) + (g 5)≤0)
    (row113:(-1/15:ℝ)*(x 0) + (-1/15:ℝ)*(x 1) + (-1/15:ℝ)*(x 2) + (-1/15:ℝ)*(x 3) + (-1/15:ℝ)*(x 4) + (-1/15:ℝ)*(x 5) + (-1/15:ℝ)*(x 6) + (-1/15:ℝ)*(x 7) + (-1/15:ℝ)*(x 8) + (-1/15:ℝ)*(x 9) + (-1/15:ℝ)*(x 10) + (-1/15:ℝ)*(x 11) + (-1/15:ℝ)*(x 12) + (-1/15:ℝ)*(x 13) + (-1/15:ℝ)*(x 14) + (g 6)≤0)
    (row115:(-1/15:ℝ)*(x 0) + (-1/15:ℝ)*(x 1) + (-1/15:ℝ)*(x 2) + (-1/15:ℝ)*(x 3) + (-1/15:ℝ)*(x 4) + (-1/15:ℝ)*(x 5) + (-1/15:ℝ)*(x 6) + (-1/15:ℝ)*(x 7) + (-1/15:ℝ)*(x 8) + (-1/15:ℝ)*(x 9) + (-1/15:ℝ)*(x 10) + (-1/15:ℝ)*(x 11) + (-1/15:ℝ)*(x 12) + (-1/15:ℝ)*(x 13) + (-1/15:ℝ)*(x 14) + (g 7)≤0)
    (row117:(-1/15:ℝ)*(x 0) + (-1/15:ℝ)*(x 1) + (-1/15:ℝ)*(x 2) + (-1/15:ℝ)*(x 3) + (-1/15:ℝ)*(x 4) + (-1/15:ℝ)*(x 5) + (-1/15:ℝ)*(x 6) + (-1/15:ℝ)*(x 7) + (-1/15:ℝ)*(x 8) + (-1/15:ℝ)*(x 9) + (-1/15:ℝ)*(x 10) + (-1/15:ℝ)*(x 11) + (-1/15:ℝ)*(x 12) + (-1/15:ℝ)*(x 13) + (-1/15:ℝ)*(x 14) + (g 8)≤0)
    (row119:(-1/15:ℝ)*(x 0) + (-1/15:ℝ)*(x 1) + (-1/15:ℝ)*(x 2) + (-1/15:ℝ)*(x 3) + (-1/15:ℝ)*(x 4) + (-1/15:ℝ)*(x 5) + (-1/15:ℝ)*(x 6) + (-1/15:ℝ)*(x 7) + (-1/15:ℝ)*(x 8) + (-1/15:ℝ)*(x 9) + (-1/15:ℝ)*(x 10) + (-1/15:ℝ)*(x 11) + (-1/15:ℝ)*(x 12) + (-1/15:ℝ)*(x 13) + (-1/15:ℝ)*(x 14) + (g 9)≤0)
    (row121:(-1/15:ℝ)*(x 0) + (-1/15:ℝ)*(x 1) + (-1/15:ℝ)*(x 2) + (-1/15:ℝ)*(x 3) + (-1/15:ℝ)*(x 4) + (-1/15:ℝ)*(x 5) + (-1/15:ℝ)*(x 6) + (-1/15:ℝ)*(x 7) + (-1/15:ℝ)*(x 8) + (-1/15:ℝ)*(x 9) + (-1/15:ℝ)*(x 10) + (-1/15:ℝ)*(x 11) + (-1/15:ℝ)*(x 12) + (-1/15:ℝ)*(x 13) + (-1/15:ℝ)*(x 14) + (g 10)≤0)
    (row123:(-1/15:ℝ)*(x 0) + (-1/15:ℝ)*(x 1) + (-1/15:ℝ)*(x 2) + (-1/15:ℝ)*(x 3) + (-1/15:ℝ)*(x 4) + (-1/15:ℝ)*(x 5) + (-1/15:ℝ)*(x 6) + (-1/15:ℝ)*(x 7) + (-1/15:ℝ)*(x 8) + (-1/15:ℝ)*(x 9) + (-1/15:ℝ)*(x 10) + (-1/15:ℝ)*(x 11) + (-1/15:ℝ)*(x 12) + (-1/15:ℝ)*(x 13) + (-1/15:ℝ)*(x 14) + (g 11)≤0)
    (row125:(-1/15:ℝ)*(x 0) + (-1/15:ℝ)*(x 1) + (-1/15:ℝ)*(x 2) + (-1/15:ℝ)*(x 3) + (-1/15:ℝ)*(x 4) + (-1/15:ℝ)*(x 5) + (-1/15:ℝ)*(x 6) + (-1/15:ℝ)*(x 7) + (-1/15:ℝ)*(x 8) + (-1/15:ℝ)*(x 9) + (-1/15:ℝ)*(x 10) + (-1/15:ℝ)*(x 11) + (-1/15:ℝ)*(x 12) + (-1/15:ℝ)*(x 13) + (-1/15:ℝ)*(x 14) + (g 12)≤0)
    (row127:(-1/15:ℝ)*(x 0) + (-1/15:ℝ)*(x 1) + (-1/15:ℝ)*(x 2) + (-1/15:ℝ)*(x 3) + (-1/15:ℝ)*(x 4) + (-1/15:ℝ)*(x 5) + (-1/15:ℝ)*(x 6) + (-1/15:ℝ)*(x 7) + (-1/15:ℝ)*(x 8) + (-1/15:ℝ)*(x 9) + (-1/15:ℝ)*(x 10) + (-1/15:ℝ)*(x 11) + (-1/15:ℝ)*(x 12) + (-1/15:ℝ)*(x 13) + (-1/15:ℝ)*(x 14) + (g 13)≤0)
    (row129:(-1/15:ℝ)*(x 0) + (-1/15:ℝ)*(x 1) + (-1/15:ℝ)*(x 2) + (-1/15:ℝ)*(x 3) + (-1/15:ℝ)*(x 4) + (-1/15:ℝ)*(x 5) + (-1/15:ℝ)*(x 6) + (-1/15:ℝ)*(x 7) + (-1/15:ℝ)*(x 8) + (-1/15:ℝ)*(x 9) + (-1/15:ℝ)*(x 10) + (-1/15:ℝ)*(x 11) + (-1/15:ℝ)*(x 12) + (-1/15:ℝ)*(x 13) + (-1/15:ℝ)*(x 14) + (g 14)≤0)
    (row131:(-1/15:ℝ)*(x 0) + (-1/15:ℝ)*(x 1) + (-1/15:ℝ)*(x 2) + (-1/15:ℝ)*(x 3) + (-1/15:ℝ)*(x 4) + (-1/15:ℝ)*(x 5) + (-1/15:ℝ)*(x 6) + (-1/15:ℝ)*(x 7) + (-1/15:ℝ)*(x 8) + (-1/15:ℝ)*(x 9) + (-1/15:ℝ)*(x 10) + (-1/15:ℝ)*(x 11) + (-1/15:ℝ)*(x 12) + (-1/15:ℝ)*(x 13) + (-1/15:ℝ)*(x 14) + (g 15)≤0)
    : (-27/3248:ℝ)*B + (-27/3248:ℝ)*C + (-9/3248:ℝ)*(y 0) + (-9/6496:ℝ)*(y 1) + (-27/32480:ℝ)*(y 2) + (-9/16240:ℝ)*(y 3) + (-9/22736:ℝ)*(y 4) + (-27/90944:ℝ)*(y 5) + (-3/12992:ℝ)*(y 6) + (-3/16240:ℝ)*(y 7) + (-27/178640:ℝ)*(y 8) + (-9/71456:ℝ)*(y 9) + (-9/84448:ℝ)*(y 10) + (-27/295568:ℝ)*(y 11) + (-9/113680:ℝ)*(y 12) + (-9/129920:ℝ)*(y 13) + (-27/441728:ℝ)*(y 14) + (1/272:ℝ)*(g 1) + (1/272:ℝ)*(g 2) + (1/272:ℝ)*(g 3) + (1/272:ℝ)*(g 4) + (1/272:ℝ)*(g 5) + (1/272:ℝ)*(g 6) + (1/272:ℝ)*(g 7) + (1/272:ℝ)*(g 8) + (1/272:ℝ)*(g 9) + (1/272:ℝ)*(g 10) + (1/272:ℝ)*(g 11) + (1/272:ℝ)*(g 12) + (1/272:ℝ)*(g 13) + (1/272:ℝ)*(g 14) + (1/272:ℝ)*(g 15)≤0:=by
    linear_combination (3/26656:ℝ)*row0 + (685/773024:ℝ)*row3 + (1165/2319072:ℝ)*row6 + (3/3248:ℝ)*row10 + (18101/7178080:ℝ)*row14 + (1789/7178080:ℝ)*row19 + (66629/25123280:ℝ)*row21 + (1233/10049312:ℝ)*row24 + (6731/15073968:ℝ)*row27 + (3/3248:ℝ)*row31 + (15711/20098624:ℝ)*row35 + (13327/20098624:ℝ)*row38 + (526973/663254592:ℝ)*row42 + (24197/82906824:ℝ)*row43 + (124143/221084864:ℝ)*row45 + (3/3248:ℝ)*row52 + (1217/10767120:ℝ)*row55 + (30059/20726706:ℝ)*row56 + (218987/165813648:ℝ)*row57 + (20861/31583552:ℝ)*row64 + (66655/94750656:ℝ)*row66 + (17525/20098624:ℝ)*row71 + (38167/60295872:ℝ)*row73 + (627/591136:ℝ)*row78 + (337/591136:ℝ)*row80 + (3629/2955680:ℝ)*row85 + (4561/8867040:ℝ)*row87 + (2501/1818880:ℝ)*row92 + (2539/5456640:ℝ)*row94 + (1329/883456:ℝ)*row99 + (373/883456:ℝ)*row101 + (1/272:ℝ)*row104 + (1/272:ℝ)*row106 + (1/272:ℝ)*row108 + (31/27608:ℝ)*row109 + (141/55216:ℝ)*row110 + (1/272:ℝ)*row111 + (1/272:ℝ)*row113 + (1/272:ℝ)*row115 + (1/272:ℝ)*row117 + (1/272:ℝ)*row119 + (1/272:ℝ)*row121 + (1/272:ℝ)*row123 + (1/272:ℝ)*row125 + (1/272:ℝ)*row127 + (1/272:ℝ)*row129 + (1/272:ℝ)*row131

/-- Same sharp bound from subset-cardinality averages. -/
theorem average_exact_active_15_sorted {F:ℝ→ℝ}{c:Fin 15→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 15)),(c i:ℝ)≤B)
    (act:∀ i:Fin 15, B≤F (c i))(sorted:Antitone c):
    1597*M.RB univ≤1624*M.HB univ:=by
  let x:Fin 15→ℝ:=fun i=>deficit F B (c i)
  let y:Fin 15→ℝ:=fun i=>surplus F B (c i)
  let g:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetG M)
  let v:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetV M)
  have v0:v 0=0:=by
    simp [v,subsetAvg_zero,subsetV_empty M muB]
  have enum:(univ:Finset (Fin 15))=({0,1,2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15)):=by decide
  have w1:subsetAvg (univ:Finset (Fin 15)) 1 (fun T=>F (top c T)-B)=(1/15:ℝ)*(y 0) + (1/15:ℝ)*(y 1) + (1/15:ℝ)*(y 2) + (1/15:ℝ)*(y 3) + (1/15:ℝ)*(y 4) + (1/15:ℝ)*(y 5) + (1/15:ℝ)*(y 6) + (1/15:ℝ)*(y 7) + (1/15:ℝ)*(y 8) + (1/15:ℝ)*(y 9) + (1/15:ℝ)*(y 10) + (1/15:ℝ)*(y 11) + (1/15:ℝ)*(y 12) + (1/15:ℝ)*(y 13) + (1/15:ℝ)*(y 14):=by
    rw [averaged_rank_max c sorted F B 0]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 15)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (1:Fin 15)∉({2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (2:Fin 15)∉({3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (3:Fin 15)∉({4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (4:Fin 15)∉({5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (5:Fin 15)∉({6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (6:Fin 15)∉({7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (7:Fin 15)∉({8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (8:Fin 15)∉({9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (9:Fin 15)∉({10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (10:Fin 15)∉({11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (11:Fin 15)∉({12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (12:Fin 15)∉({13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (13:Fin 15)∉({14}:Finset (Fin 15))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v1:v 1=(1/15:ℝ)*(y 0) + (1/15:ℝ)*(y 1) + (1/15:ℝ)*(y 2) + (1/15:ℝ)*(y 3) + (1/15:ℝ)*(y 4) + (1/15:ℝ)*(y 5) + (1/15:ℝ)*(y 6) + (1/15:ℝ)*(y 7) + (1/15:ℝ)*(y 8) + (1/15:ℝ)*(y 9) + (1/15:ℝ)*(y 10) + (1/15:ℝ)*(y 11) + (1/15:ℝ)*(y 12) + (1/15:ℝ)*(y 13) + (1/15:ℝ)*(y 14):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 0 (by simp)
    change v 1=subsetAvg univ 1 (fun T=>F (top c T)-B)+v 0 at H
    linarith only [H,w1,v0]
  have w2:subsetAvg (univ:Finset (Fin 15)) 2 (fun T=>F (top c T)-B)=(2/15:ℝ)*(y 0) + (13/105:ℝ)*(y 1) + (4/35:ℝ)*(y 2) + (11/105:ℝ)*(y 3) + (2/21:ℝ)*(y 4) + (3/35:ℝ)*(y 5) + (8/105:ℝ)*(y 6) + (1/15:ℝ)*(y 7) + (2/35:ℝ)*(y 8) + (1/21:ℝ)*(y 9) + (4/105:ℝ)*(y 10) + (1/35:ℝ)*(y 11) + (2/105:ℝ)*(y 12) + (1/105:ℝ)*(y 13):=by
    rw [averaged_rank_max c sorted F B 1]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 15)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (1:Fin 15)∉({2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (2:Fin 15)∉({3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (3:Fin 15)∉({4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (4:Fin 15)∉({5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (5:Fin 15)∉({6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (6:Fin 15)∉({7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (7:Fin 15)∉({8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (8:Fin 15)∉({9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (9:Fin 15)∉({10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (10:Fin 15)∉({11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (11:Fin 15)∉({12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (12:Fin 15)∉({13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (13:Fin 15)∉({14}:Finset (Fin 15))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v2:v 2=(1/5:ℝ)*(y 0) + (4/21:ℝ)*(y 1) + (19/105:ℝ)*(y 2) + (6/35:ℝ)*(y 3) + (17/105:ℝ)*(y 4) + (16/105:ℝ)*(y 5) + (1/7:ℝ)*(y 6) + (2/15:ℝ)*(y 7) + (13/105:ℝ)*(y 8) + (4/35:ℝ)*(y 9) + (11/105:ℝ)*(y 10) + (2/21:ℝ)*(y 11) + (3/35:ℝ)*(y 12) + (8/105:ℝ)*(y 13) + (1/15:ℝ)*(y 14):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 1 (by simp)
    change v 2=subsetAvg univ 2 (fun T=>F (top c T)-B)+v 1 at H
    linarith only [H,w2,v1]
  have w3:subsetAvg (univ:Finset (Fin 15)) 3 (fun T=>F (top c T)-B)=(1/5:ℝ)*(y 0) + (6/35:ℝ)*(y 1) + (66/455:ℝ)*(y 2) + (11/91:ℝ)*(y 3) + (9/91:ℝ)*(y 4) + (36/455:ℝ)*(y 5) + (4/65:ℝ)*(y 6) + (3/65:ℝ)*(y 7) + (3/91:ℝ)*(y 8) + (2/91:ℝ)*(y 9) + (6/455:ℝ)*(y 10) + (3/455:ℝ)*(y 11) + (1/455:ℝ)*(y 12):=by
    rw [averaged_rank_max c sorted F B 2]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 15)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (1:Fin 15)∉({2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (2:Fin 15)∉({3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (3:Fin 15)∉({4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (4:Fin 15)∉({5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (5:Fin 15)∉({6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (6:Fin 15)∉({7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (7:Fin 15)∉({8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (8:Fin 15)∉({9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (9:Fin 15)∉({10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (10:Fin 15)∉({11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (11:Fin 15)∉({12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (12:Fin 15)∉({13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (13:Fin 15)∉({14}:Finset (Fin 15))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v3:v 3=(2/5:ℝ)*(y 0) + (38/105:ℝ)*(y 1) + (89/273:ℝ)*(y 2) + (19/65:ℝ)*(y 3) + (356/1365:ℝ)*(y 4) + (316/1365:ℝ)*(y 5) + (93/455:ℝ)*(y 6) + (7/39:ℝ)*(y 7) + (214/1365:ℝ)*(y 8) + (62/455:ℝ)*(y 9) + (23/195:ℝ)*(y 10) + (139/1365:ℝ)*(y 11) + (8/91:ℝ)*(y 12) + (8/105:ℝ)*(y 13) + (1/15:ℝ)*(y 14):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 2 (by simp)
    change v 3=subsetAvg univ 3 (fun T=>F (top c T)-B)+v 2 at H
    linarith only [H,w3,v2]
  have w4:subsetAvg (univ:Finset (Fin 15)) 4 (fun T=>F (top c T)-B)=(4/15:ℝ)*(y 0) + (22/105:ℝ)*(y 1) + (44/273:ℝ)*(y 2) + (11/91:ℝ)*(y 3) + (8/91:ℝ)*(y 4) + (4/65:ℝ)*(y 5) + (8/195:ℝ)*(y 6) + (1/39:ℝ)*(y 7) + (4/273:ℝ)*(y 8) + (2/273:ℝ)*(y 9) + (4/1365:ℝ)*(y 10) + (1/1365:ℝ)*(y 11):=by
    rw [averaged_rank_max c sorted F B 3]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 15)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (1:Fin 15)∉({2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (2:Fin 15)∉({3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (3:Fin 15)∉({4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (4:Fin 15)∉({5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (5:Fin 15)∉({6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (6:Fin 15)∉({7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (7:Fin 15)∉({8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (8:Fin 15)∉({9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (9:Fin 15)∉({10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (10:Fin 15)∉({11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (11:Fin 15)∉({12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (12:Fin 15)∉({13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (13:Fin 15)∉({14}:Finset (Fin 15))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v4:v 4=(2/3:ℝ)*(y 0) + (4/7:ℝ)*(y 1) + (19/39:ℝ)*(y 2) + (188/455:ℝ)*(y 3) + (68/195:ℝ)*(y 4) + (80/273:ℝ)*(y 5) + (67/273:ℝ)*(y 6) + (8/39:ℝ)*(y 7) + (6/35:ℝ)*(y 8) + (28/195:ℝ)*(y 9) + (11/91:ℝ)*(y 10) + (4/39:ℝ)*(y 11) + (8/91:ℝ)*(y 12) + (8/105:ℝ)*(y 13) + (1/15:ℝ)*(y 14):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 3 (by simp)
    change v 4=subsetAvg univ 4 (fun T=>F (top c T)-B)+v 3 at H
    linarith only [H,w4,v3]
  have w5:subsetAvg (univ:Finset (Fin 15)) 5 (fun T=>F (top c T)-B)=(1/3:ℝ)*(y 0) + (5/21:ℝ)*(y 1) + (15/91:ℝ)*(y 2) + (10/91:ℝ)*(y 3) + (10/143:ℝ)*(y 4) + (6/143:ℝ)*(y 5) + (10/429:ℝ)*(y 6) + (5/429:ℝ)*(y 7) + (5/1001:ℝ)*(y 8) + (5/3003:ℝ)*(y 9) + (1/3003:ℝ)*(y 10):=by
    rw [averaged_rank_max c sorted F B 4]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 15)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (1:Fin 15)∉({2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (2:Fin 15)∉({3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (3:Fin 15)∉({4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (4:Fin 15)∉({5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (5:Fin 15)∉({6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (6:Fin 15)∉({7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (7:Fin 15)∉({8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (8:Fin 15)∉({9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (9:Fin 15)∉({10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (10:Fin 15)∉({11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (11:Fin 15)∉({12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (12:Fin 15)∉({13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (13:Fin 15)∉({14}:Finset (Fin 15))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v5:v 5=(y 0) + (17/21:ℝ)*(y 1) + (178/273:ℝ)*(y 2) + (34/65:ℝ)*(y 3) + (898/2145:ℝ)*(y 4) + (1006/3003:ℝ)*(y 5) + (269/1001:ℝ)*(y 6) + (31/143:ℝ)*(y 7) + (883/5005:ℝ)*(y 8) + (727/5005:ℝ)*(y 9) + (4/33:ℝ)*(y 10) + (4/39:ℝ)*(y 11) + (8/91:ℝ)*(y 12) + (8/105:ℝ)*(y 13) + (1/15:ℝ)*(y 14):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 4 (by simp)
    change v 5=subsetAvg univ 5 (fun T=>F (top c T)-B)+v 4 at H
    linarith only [H,w5,v4]
  have w6:subsetAvg (univ:Finset (Fin 15)) 6 (fun T=>F (top c T)-B)=(2/5:ℝ)*(y 0) + (9/35:ℝ)*(y 1) + (72/455:ℝ)*(y 2) + (6/65:ℝ)*(y 3) + (36/715:ℝ)*(y 4) + (18/715:ℝ)*(y 5) + (8/715:ℝ)*(y 6) + (3/715:ℝ)*(y 7) + (6/5005:ℝ)*(y 8) + (1/5005:ℝ)*(y 9):=by
    rw [averaged_rank_max c sorted F B 5]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 15)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (1:Fin 15)∉({2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (2:Fin 15)∉({3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (3:Fin 15)∉({4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (4:Fin 15)∉({5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (5:Fin 15)∉({6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (6:Fin 15)∉({7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (7:Fin 15)∉({8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (8:Fin 15)∉({9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (9:Fin 15)∉({10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (10:Fin 15)∉({11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (11:Fin 15)∉({12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (12:Fin 15)∉({13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (13:Fin 15)∉({14}:Finset (Fin 15))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v6:v 6=(7/5:ℝ)*(y 0) + (16/15:ℝ)*(y 1) + (158/195:ℝ)*(y 2) + (8/13:ℝ)*(y 3) + (1006/2145:ℝ)*(y 4) + (416/1155:ℝ)*(y 5) + (1401/5005:ℝ)*(y 6) + (158/715:ℝ)*(y 7) + (127/715:ℝ)*(y 8) + (8/55:ℝ)*(y 9) + (4/33:ℝ)*(y 10) + (4/39:ℝ)*(y 11) + (8/91:ℝ)*(y 12) + (8/105:ℝ)*(y 13) + (1/15:ℝ)*(y 14):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 5 (by simp)
    change v 6=subsetAvg univ 6 (fun T=>F (top c T)-B)+v 5 at H
    linarith only [H,w6,v5]
  have w7:subsetAvg (univ:Finset (Fin 15)) 7 (fun T=>F (top c T)-B)=(7/15:ℝ)*(y 0) + (4/15:ℝ)*(y 1) + (28/195:ℝ)*(y 2) + (14/195:ℝ)*(y 3) + (14/429:ℝ)*(y 4) + (28/2145:ℝ)*(y 5) + (28/6435:ℝ)*(y 6) + (7/6435:ℝ)*(y 7) + (1/6435:ℝ)*(y 8):=by
    rw [averaged_rank_max c sorted F B 6]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 15)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (1:Fin 15)∉({2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (2:Fin 15)∉({3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (3:Fin 15)∉({4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (4:Fin 15)∉({5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (5:Fin 15)∉({6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (6:Fin 15)∉({7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (7:Fin 15)∉({8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (8:Fin 15)∉({9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (9:Fin 15)∉({10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (10:Fin 15)∉({11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (11:Fin 15)∉({12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (12:Fin 15)∉({13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (13:Fin 15)∉({14}:Finset (Fin 15))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v7:v 7=(28/15:ℝ)*(y 0) + (4/3:ℝ)*(y 1) + (62/65:ℝ)*(y 2) + (134/195:ℝ)*(y 3) + (1076/2145:ℝ)*(y 4) + (1868/5005:ℝ)*(y 5) + (197/693:ℝ)*(y 6) + (1429/6435:ℝ)*(y 7) + (8/45:ℝ)*(y 8) + (8/55:ℝ)*(y 9) + (4/33:ℝ)*(y 10) + (4/39:ℝ)*(y 11) + (8/91:ℝ)*(y 12) + (8/105:ℝ)*(y 13) + (1/15:ℝ)*(y 14):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 6 (by simp)
    change v 7=subsetAvg univ 7 (fun T=>F (top c T)-B)+v 6 at H
    linarith only [H,w7,v6]
  have w8:subsetAvg (univ:Finset (Fin 15)) 8 (fun T=>F (top c T)-B)=(8/15:ℝ)*(y 0) + (4/15:ℝ)*(y 1) + (8/65:ℝ)*(y 2) + (2/39:ℝ)*(y 3) + (8/429:ℝ)*(y 4) + (4/715:ℝ)*(y 5) + (8/6435:ℝ)*(y 6) + (1/6435:ℝ)*(y 7):=by
    rw [averaged_rank_max c sorted F B 7]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 15)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (1:Fin 15)∉({2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (2:Fin 15)∉({3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (3:Fin 15)∉({4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (4:Fin 15)∉({5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (5:Fin 15)∉({6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (6:Fin 15)∉({7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (7:Fin 15)∉({8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (8:Fin 15)∉({9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (9:Fin 15)∉({10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (10:Fin 15)∉({11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (11:Fin 15)∉({12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (12:Fin 15)∉({13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (13:Fin 15)∉({14}:Finset (Fin 15))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v8:v 8=(12/5:ℝ)*(y 0) + (8/5:ℝ)*(y 1) + (14/13:ℝ)*(y 2) + (48/65:ℝ)*(y 3) + (372/715:ℝ)*(y 4) + (1896/5005:ℝ)*(y 5) + (1429/5005:ℝ)*(y 6) + (2/9:ℝ)*(y 7) + (8/45:ℝ)*(y 8) + (8/55:ℝ)*(y 9) + (4/33:ℝ)*(y 10) + (4/39:ℝ)*(y 11) + (8/91:ℝ)*(y 12) + (8/105:ℝ)*(y 13) + (1/15:ℝ)*(y 14):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 7 (by simp)
    change v 8=subsetAvg univ 8 (fun T=>F (top c T)-B)+v 7 at H
    linarith only [H,w8,v7]
  have w9:subsetAvg (univ:Finset (Fin 15)) 9 (fun T=>F (top c T)-B)=(3/5:ℝ)*(y 0) + (9/35:ℝ)*(y 1) + (9/91:ℝ)*(y 2) + (3/91:ℝ)*(y 3) + (9/1001:ℝ)*(y 4) + (9/5005:ℝ)*(y 5) + (1/5005:ℝ)*(y 6):=by
    rw [averaged_rank_max c sorted F B 8]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 15)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (1:Fin 15)∉({2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (2:Fin 15)∉({3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (3:Fin 15)∉({4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (4:Fin 15)∉({5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (5:Fin 15)∉({6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (6:Fin 15)∉({7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (7:Fin 15)∉({8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (8:Fin 15)∉({9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (9:Fin 15)∉({10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (10:Fin 15)∉({11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (11:Fin 15)∉({12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (12:Fin 15)∉({13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (13:Fin 15)∉({14}:Finset (Fin 15))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v9:v 9=3*(y 0) + (13/7:ℝ)*(y 1) + (107/91:ℝ)*(y 2) + (27/35:ℝ)*(y 3) + (2649/5005:ℝ)*(y 4) + (381/1001:ℝ)*(y 5) + (2/7:ℝ)*(y 6) + (2/9:ℝ)*(y 7) + (8/45:ℝ)*(y 8) + (8/55:ℝ)*(y 9) + (4/33:ℝ)*(y 10) + (4/39:ℝ)*(y 11) + (8/91:ℝ)*(y 12) + (8/105:ℝ)*(y 13) + (1/15:ℝ)*(y 14):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 8 (by simp)
    change v 9=subsetAvg univ 9 (fun T=>F (top c T)-B)+v 8 at H
    linarith only [H,w9,v8]
  have w10:subsetAvg (univ:Finset (Fin 15)) 10 (fun T=>F (top c T)-B)=(2/3:ℝ)*(y 0) + (5/21:ℝ)*(y 1) + (20/273:ℝ)*(y 2) + (5/273:ℝ)*(y 3) + (10/3003:ℝ)*(y 4) + (1/3003:ℝ)*(y 5):=by
    rw [averaged_rank_max c sorted F B 9]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 15)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (1:Fin 15)∉({2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (2:Fin 15)∉({3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (3:Fin 15)∉({4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (4:Fin 15)∉({5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (5:Fin 15)∉({6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (6:Fin 15)∉({7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (7:Fin 15)∉({8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (8:Fin 15)∉({9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (9:Fin 15)∉({10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (10:Fin 15)∉({11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (11:Fin 15)∉({12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (12:Fin 15)∉({13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (13:Fin 15)∉({14}:Finset (Fin 15))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v10:v 10=(11/3:ℝ)*(y 0) + (44/21:ℝ)*(y 1) + (341/273:ℝ)*(y 2) + (154/195:ℝ)*(y 3) + (727/1365:ℝ)*(y 4) + (8/21:ℝ)*(y 5) + (2/7:ℝ)*(y 6) + (2/9:ℝ)*(y 7) + (8/45:ℝ)*(y 8) + (8/55:ℝ)*(y 9) + (4/33:ℝ)*(y 10) + (4/39:ℝ)*(y 11) + (8/91:ℝ)*(y 12) + (8/105:ℝ)*(y 13) + (1/15:ℝ)*(y 14):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 9 (by simp)
    change v 10=subsetAvg univ 10 (fun T=>F (top c T)-B)+v 9 at H
    linarith only [H,w10,v9]
  have w11:subsetAvg (univ:Finset (Fin 15)) 11 (fun T=>F (top c T)-B)=(11/15:ℝ)*(y 0) + (22/105:ℝ)*(y 1) + (22/455:ℝ)*(y 2) + (11/1365:ℝ)*(y 3) + (1/1365:ℝ)*(y 4):=by
    rw [averaged_rank_max c sorted F B 10]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 15)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (1:Fin 15)∉({2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (2:Fin 15)∉({3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (3:Fin 15)∉({4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (4:Fin 15)∉({5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (5:Fin 15)∉({6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (6:Fin 15)∉({7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (7:Fin 15)∉({8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (8:Fin 15)∉({9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (9:Fin 15)∉({10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (10:Fin 15)∉({11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (11:Fin 15)∉({12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (12:Fin 15)∉({13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (13:Fin 15)∉({14}:Finset (Fin 15))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v11:v 11=(22/5:ℝ)*(y 0) + (242/105:ℝ)*(y 1) + (253/195:ℝ)*(y 2) + (363/455:ℝ)*(y 3) + (8/15:ℝ)*(y 4) + (8/21:ℝ)*(y 5) + (2/7:ℝ)*(y 6) + (2/9:ℝ)*(y 7) + (8/45:ℝ)*(y 8) + (8/55:ℝ)*(y 9) + (4/33:ℝ)*(y 10) + (4/39:ℝ)*(y 11) + (8/91:ℝ)*(y 12) + (8/105:ℝ)*(y 13) + (1/15:ℝ)*(y 14):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 10 (by simp)
    change v 11=subsetAvg univ 11 (fun T=>F (top c T)-B)+v 10 at H
    linarith only [H,w11,v10]
  have w12:subsetAvg (univ:Finset (Fin 15)) 12 (fun T=>F (top c T)-B)=(4/5:ℝ)*(y 0) + (6/35:ℝ)*(y 1) + (12/455:ℝ)*(y 2) + (1/455:ℝ)*(y 3):=by
    rw [averaged_rank_max c sorted F B 11]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 15)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (1:Fin 15)∉({2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (2:Fin 15)∉({3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (3:Fin 15)∉({4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (4:Fin 15)∉({5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (5:Fin 15)∉({6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (6:Fin 15)∉({7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (7:Fin 15)∉({8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (8:Fin 15)∉({9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (9:Fin 15)∉({10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (10:Fin 15)∉({11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (11:Fin 15)∉({12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (12:Fin 15)∉({13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (13:Fin 15)∉({14}:Finset (Fin 15))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v12:v 12=(26/5:ℝ)*(y 0) + (52/21:ℝ)*(y 1) + (139/105:ℝ)*(y 2) + (4/5:ℝ)*(y 3) + (8/15:ℝ)*(y 4) + (8/21:ℝ)*(y 5) + (2/7:ℝ)*(y 6) + (2/9:ℝ)*(y 7) + (8/45:ℝ)*(y 8) + (8/55:ℝ)*(y 9) + (4/33:ℝ)*(y 10) + (4/39:ℝ)*(y 11) + (8/91:ℝ)*(y 12) + (8/105:ℝ)*(y 13) + (1/15:ℝ)*(y 14):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 11 (by simp)
    change v 12=subsetAvg univ 12 (fun T=>F (top c T)-B)+v 11 at H
    linarith only [H,w12,v11]
  have w13:subsetAvg (univ:Finset (Fin 15)) 13 (fun T=>F (top c T)-B)=(13/15:ℝ)*(y 0) + (13/105:ℝ)*(y 1) + (1/105:ℝ)*(y 2):=by
    rw [averaged_rank_max c sorted F B 12]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 15)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (1:Fin 15)∉({2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (2:Fin 15)∉({3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (3:Fin 15)∉({4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (4:Fin 15)∉({5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (5:Fin 15)∉({6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (6:Fin 15)∉({7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (7:Fin 15)∉({8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (8:Fin 15)∉({9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (9:Fin 15)∉({10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (10:Fin 15)∉({11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (11:Fin 15)∉({12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (12:Fin 15)∉({13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (13:Fin 15)∉({14}:Finset (Fin 15))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v13:v 13=(91/15:ℝ)*(y 0) + (13/5:ℝ)*(y 1) + (4/3:ℝ)*(y 2) + (4/5:ℝ)*(y 3) + (8/15:ℝ)*(y 4) + (8/21:ℝ)*(y 5) + (2/7:ℝ)*(y 6) + (2/9:ℝ)*(y 7) + (8/45:ℝ)*(y 8) + (8/55:ℝ)*(y 9) + (4/33:ℝ)*(y 10) + (4/39:ℝ)*(y 11) + (8/91:ℝ)*(y 12) + (8/105:ℝ)*(y 13) + (1/15:ℝ)*(y 14):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 12 (by simp)
    change v 13=subsetAvg univ 13 (fun T=>F (top c T)-B)+v 12 at H
    linarith only [H,w13,v12]
  have w14:subsetAvg (univ:Finset (Fin 15)) 14 (fun T=>F (top c T)-B)=(14/15:ℝ)*(y 0) + (1/15:ℝ)*(y 1):=by
    rw [averaged_rank_max c sorted F B 13]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 15)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (1:Fin 15)∉({2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (2:Fin 15)∉({3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (3:Fin 15)∉({4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (4:Fin 15)∉({5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (5:Fin 15)∉({6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (6:Fin 15)∉({7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (7:Fin 15)∉({8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (8:Fin 15)∉({9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (9:Fin 15)∉({10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (10:Fin 15)∉({11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (11:Fin 15)∉({12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (12:Fin 15)∉({13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (13:Fin 15)∉({14}:Finset (Fin 15))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v14:v 14=7*(y 0) + (8/3:ℝ)*(y 1) + (4/3:ℝ)*(y 2) + (4/5:ℝ)*(y 3) + (8/15:ℝ)*(y 4) + (8/21:ℝ)*(y 5) + (2/7:ℝ)*(y 6) + (2/9:ℝ)*(y 7) + (8/45:ℝ)*(y 8) + (8/55:ℝ)*(y 9) + (4/33:ℝ)*(y 10) + (4/39:ℝ)*(y 11) + (8/91:ℝ)*(y 12) + (8/105:ℝ)*(y 13) + (1/15:ℝ)*(y 14):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 13 (by simp)
    change v 14=subsetAvg univ 14 (fun T=>F (top c T)-B)+v 13 at H
    linarith only [H,w14,v13]
  have w15:subsetAvg (univ:Finset (Fin 15)) 15 (fun T=>F (top c T)-B)=(y 0):=by
    rw [averaged_rank_max c sorted F B 14]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 15)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (1:Fin 15)∉({2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (2:Fin 15)∉({3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (3:Fin 15)∉({4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (4:Fin 15)∉({5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (5:Fin 15)∉({6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (6:Fin 15)∉({7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (7:Fin 15)∉({8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (8:Fin 15)∉({9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (9:Fin 15)∉({10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (10:Fin 15)∉({11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (11:Fin 15)∉({12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (12:Fin 15)∉({13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (13:Fin 15)∉({14}:Finset (Fin 15))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v15:v 15=8*(y 0) + (8/3:ℝ)*(y 1) + (4/3:ℝ)*(y 2) + (4/5:ℝ)*(y 3) + (8/15:ℝ)*(y 4) + (8/21:ℝ)*(y 5) + (2/7:ℝ)*(y 6) + (2/9:ℝ)*(y 7) + (8/45:ℝ)*(y 8) + (8/55:ℝ)*(y 9) + (4/33:ℝ)*(y 10) + (4/39:ℝ)*(y 11) + (8/91:ℝ)*(y 12) + (8/105:ℝ)*(y 13) + (1/15:ℝ)*(y 14):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 14 (by simp)
    change v 15=subsetAvg univ 15 (fun T=>F (top c T)-B)+v 14 at H
    linarith only [H,w15,v14]
  have row0:-1*(F 0) + (x 0) + (y 0)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 0))]
  have row3:-1*(F B) + 3*(x 0) + 2*(y 0)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 0)) (bounds 0 (mem_univ _)) muB (act 0)).2.2.2]
  have row6:-1*(y 0) + (y 1)≤0:=by
    have Q:(c 1:ℝ)≤c 0:=by exact_mod_cast sorted (by decide : (0:Fin 15)≤1)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row10:-1*(F B) + 3*(x 1) + 2*(y 1)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 1)) (bounds 1 (mem_univ _)) muB (act 1)).2.2.2]
  have row14:-1*(F 0) + (x 2) + (y 2)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 2))]
  have row19:(x 2) + -1*(x 3)≤0:=by
    have Q:(c 3:ℝ)≤c 2:=by exact_mod_cast sorted (by decide : (2:Fin 15)≤3)
    dsimp [x,deficit]
    linarith only [max_le_max_right (F 0) Q]
  have row21:-1*(F 0) + (x 3) + (y 3)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 3))]
  have row24:-1*(F B) + 3*(x 3) + 2*(y 3)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 3)) (bounds 3 (mem_univ _)) muB (act 3)).2.2.2]
  have row27:-1*(y 3) + (y 4)≤0:=by
    have Q:(c 4:ℝ)≤c 3:=by exact_mod_cast sorted (by decide : (3:Fin 15)≤4)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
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
  have row43:-1*B + (F 0) + (x 6)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 6:ℝ)]
  have row45:-1*(F B) + 3*(x 6) + 2*(y 6)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 6)) (bounds 6 (mem_univ _)) muB (act 6)).2.2.2]
  have row52:-1*(F B) + 3*(x 7) + 2*(y 7)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 7)) (bounds 7 (mem_univ _)) muB (act 7)).2.2.2]
  have row55:-1*(y 7) + (y 8)≤0:=by
    have Q:(c 8:ℝ)≤c 7:=by exact_mod_cast sorted (by decide : (7:Fin 15)≤8)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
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
  have row99:-1*B + (F 0) + (x 14)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 14:ℝ)]
  have row101:-1*(F B) + 3*(x 14) + 2*(y 14)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 14)) (bounds 14 (mem_univ _)) muB (act 14)).2.2.2]
  have avgX:xAvg F B c univ=(1/15:ℝ)*(x 0) + (1/15:ℝ)*(x 1) + (1/15:ℝ)*(x 2) + (1/15:ℝ)*(x 3) + (1/15:ℝ)*(x 4) + (1/15:ℝ)*(x 5) + (1/15:ℝ)*(x 6) + (1/15:ℝ)*(x 7) + (1/15:ℝ)*(x 8) + (1/15:ℝ)*(x 9) + (1/15:ℝ)*(x 10) + (1/15:ℝ)*(x 11) + (1/15:ℝ)*(x 12) + (1/15:ℝ)*(x 13) + (1/15:ℝ)*(x 14):=by
    unfold xAvg average
    simp only [card_univ,Fintype.card_fin]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 15)∉({1,2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (1:Fin 15)∉({2,3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (2:Fin 15)∉({3,4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (3:Fin 15)∉({4,5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (4:Fin 15)∉({5,6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (5:Fin 15)∉({6,7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (6:Fin 15)∉({7,8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (7:Fin 15)∉({8,9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (8:Fin 15)∉({9,10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (9:Fin 15)∉({10,11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (10:Fin 15)∉({11,12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (11:Fin 15)∉({12,13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (12:Fin 15)∉({13,14}:Finset (Fin 15))),Finset.sum_insert (by decide : (13:Fin 15)∉({14}:Finset (Fin 15))),Finset.sum_singleton]
    norm_num [x] <;> ring
  have row104:(-1/15:ℝ)*(y 0) + (-1/15:ℝ)*(y 1) + (-1/15:ℝ)*(y 2) + (-1/15:ℝ)*(y 3) + (-1/15:ℝ)*(y 4) + (-1/15:ℝ)*(y 5) + (-1/15:ℝ)*(y 6) + (-1/15:ℝ)*(y 7) + (-1/15:ℝ)*(y 8) + (-1/15:ℝ)*(y 9) + (-1/15:ℝ)*(y 10) + (-1/15:ℝ)*(y 11) + (-1/15:ℝ)*(y 12) + (-1/15:ℝ)*(y 13) + (-1/15:ℝ)*(y 14) + (g 1)≤0:=by
    have A:=averaged_G_le_V M 1
    change g 1≤v 1 at A
    rw [v1] at A
    linarith only [A]
  have row106:(-1/5:ℝ)*(y 0) + (-4/21:ℝ)*(y 1) + (-19/105:ℝ)*(y 2) + (-6/35:ℝ)*(y 3) + (-17/105:ℝ)*(y 4) + (-16/105:ℝ)*(y 5) + (-1/7:ℝ)*(y 6) + (-2/15:ℝ)*(y 7) + (-13/105:ℝ)*(y 8) + (-4/35:ℝ)*(y 9) + (-11/105:ℝ)*(y 10) + (-2/21:ℝ)*(y 11) + (-3/35:ℝ)*(y 12) + (-8/105:ℝ)*(y 13) + (-1/15:ℝ)*(y 14) + (g 2)≤0:=by
    have A:=averaged_G_le_V M 2
    change g 2≤v 2 at A
    rw [v2] at A
    linarith only [A]
  have row108:(-2/5:ℝ)*(y 0) + (-38/105:ℝ)*(y 1) + (-89/273:ℝ)*(y 2) + (-19/65:ℝ)*(y 3) + (-356/1365:ℝ)*(y 4) + (-316/1365:ℝ)*(y 5) + (-93/455:ℝ)*(y 6) + (-7/39:ℝ)*(y 7) + (-214/1365:ℝ)*(y 8) + (-62/455:ℝ)*(y 9) + (-23/195:ℝ)*(y 10) + (-139/1365:ℝ)*(y 11) + (-8/91:ℝ)*(y 12) + (-8/105:ℝ)*(y 13) + (-1/15:ℝ)*(y 14) + (g 3)≤0:=by
    have A:=averaged_G_le_V M 3
    change g 3≤v 3 at A
    rw [v3] at A
    linarith only [A]
  have row109:(-1/15:ℝ)*(x 0) + (-1/15:ℝ)*(x 1) + (-1/15:ℝ)*(x 2) + (-1/15:ℝ)*(x 3) + (-1/15:ℝ)*(x 4) + (-1/15:ℝ)*(x 5) + (-1/15:ℝ)*(x 6) + (-1/15:ℝ)*(x 7) + (-1/15:ℝ)*(x 8) + (-1/15:ℝ)*(x 9) + (-1/15:ℝ)*(x 10) + (-1/15:ℝ)*(x 11) + (-1/15:ℝ)*(x 12) + (-1/15:ℝ)*(x 13) + (-1/15:ℝ)*(x 14) + (g 4)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 4 (by decide) (by simp)
    change g 4≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row110:(-2/3:ℝ)*(y 0) + (-4/7:ℝ)*(y 1) + (-19/39:ℝ)*(y 2) + (-188/455:ℝ)*(y 3) + (-68/195:ℝ)*(y 4) + (-80/273:ℝ)*(y 5) + (-67/273:ℝ)*(y 6) + (-8/39:ℝ)*(y 7) + (-6/35:ℝ)*(y 8) + (-28/195:ℝ)*(y 9) + (-11/91:ℝ)*(y 10) + (-4/39:ℝ)*(y 11) + (-8/91:ℝ)*(y 12) + (-8/105:ℝ)*(y 13) + (-1/15:ℝ)*(y 14) + (g 4)≤0:=by
    have A:=averaged_G_le_V M 4
    change g 4≤v 4 at A
    rw [v4] at A
    linarith only [A]
  have row111:(-1/15:ℝ)*(x 0) + (-1/15:ℝ)*(x 1) + (-1/15:ℝ)*(x 2) + (-1/15:ℝ)*(x 3) + (-1/15:ℝ)*(x 4) + (-1/15:ℝ)*(x 5) + (-1/15:ℝ)*(x 6) + (-1/15:ℝ)*(x 7) + (-1/15:ℝ)*(x 8) + (-1/15:ℝ)*(x 9) + (-1/15:ℝ)*(x 10) + (-1/15:ℝ)*(x 11) + (-1/15:ℝ)*(x 12) + (-1/15:ℝ)*(x 13) + (-1/15:ℝ)*(x 14) + (g 5)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 5 (by decide) (by simp)
    change g 5≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row113:(-1/15:ℝ)*(x 0) + (-1/15:ℝ)*(x 1) + (-1/15:ℝ)*(x 2) + (-1/15:ℝ)*(x 3) + (-1/15:ℝ)*(x 4) + (-1/15:ℝ)*(x 5) + (-1/15:ℝ)*(x 6) + (-1/15:ℝ)*(x 7) + (-1/15:ℝ)*(x 8) + (-1/15:ℝ)*(x 9) + (-1/15:ℝ)*(x 10) + (-1/15:ℝ)*(x 11) + (-1/15:ℝ)*(x 12) + (-1/15:ℝ)*(x 13) + (-1/15:ℝ)*(x 14) + (g 6)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 6 (by decide) (by simp)
    change g 6≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row115:(-1/15:ℝ)*(x 0) + (-1/15:ℝ)*(x 1) + (-1/15:ℝ)*(x 2) + (-1/15:ℝ)*(x 3) + (-1/15:ℝ)*(x 4) + (-1/15:ℝ)*(x 5) + (-1/15:ℝ)*(x 6) + (-1/15:ℝ)*(x 7) + (-1/15:ℝ)*(x 8) + (-1/15:ℝ)*(x 9) + (-1/15:ℝ)*(x 10) + (-1/15:ℝ)*(x 11) + (-1/15:ℝ)*(x 12) + (-1/15:ℝ)*(x 13) + (-1/15:ℝ)*(x 14) + (g 7)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 7 (by decide) (by simp)
    change g 7≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row117:(-1/15:ℝ)*(x 0) + (-1/15:ℝ)*(x 1) + (-1/15:ℝ)*(x 2) + (-1/15:ℝ)*(x 3) + (-1/15:ℝ)*(x 4) + (-1/15:ℝ)*(x 5) + (-1/15:ℝ)*(x 6) + (-1/15:ℝ)*(x 7) + (-1/15:ℝ)*(x 8) + (-1/15:ℝ)*(x 9) + (-1/15:ℝ)*(x 10) + (-1/15:ℝ)*(x 11) + (-1/15:ℝ)*(x 12) + (-1/15:ℝ)*(x 13) + (-1/15:ℝ)*(x 14) + (g 8)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 8 (by decide) (by simp)
    change g 8≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row119:(-1/15:ℝ)*(x 0) + (-1/15:ℝ)*(x 1) + (-1/15:ℝ)*(x 2) + (-1/15:ℝ)*(x 3) + (-1/15:ℝ)*(x 4) + (-1/15:ℝ)*(x 5) + (-1/15:ℝ)*(x 6) + (-1/15:ℝ)*(x 7) + (-1/15:ℝ)*(x 8) + (-1/15:ℝ)*(x 9) + (-1/15:ℝ)*(x 10) + (-1/15:ℝ)*(x 11) + (-1/15:ℝ)*(x 12) + (-1/15:ℝ)*(x 13) + (-1/15:ℝ)*(x 14) + (g 9)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 9 (by decide) (by simp)
    change g 9≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row121:(-1/15:ℝ)*(x 0) + (-1/15:ℝ)*(x 1) + (-1/15:ℝ)*(x 2) + (-1/15:ℝ)*(x 3) + (-1/15:ℝ)*(x 4) + (-1/15:ℝ)*(x 5) + (-1/15:ℝ)*(x 6) + (-1/15:ℝ)*(x 7) + (-1/15:ℝ)*(x 8) + (-1/15:ℝ)*(x 9) + (-1/15:ℝ)*(x 10) + (-1/15:ℝ)*(x 11) + (-1/15:ℝ)*(x 12) + (-1/15:ℝ)*(x 13) + (-1/15:ℝ)*(x 14) + (g 10)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 10 (by decide) (by simp)
    change g 10≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row123:(-1/15:ℝ)*(x 0) + (-1/15:ℝ)*(x 1) + (-1/15:ℝ)*(x 2) + (-1/15:ℝ)*(x 3) + (-1/15:ℝ)*(x 4) + (-1/15:ℝ)*(x 5) + (-1/15:ℝ)*(x 6) + (-1/15:ℝ)*(x 7) + (-1/15:ℝ)*(x 8) + (-1/15:ℝ)*(x 9) + (-1/15:ℝ)*(x 10) + (-1/15:ℝ)*(x 11) + (-1/15:ℝ)*(x 12) + (-1/15:ℝ)*(x 13) + (-1/15:ℝ)*(x 14) + (g 11)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 11 (by decide) (by simp)
    change g 11≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row125:(-1/15:ℝ)*(x 0) + (-1/15:ℝ)*(x 1) + (-1/15:ℝ)*(x 2) + (-1/15:ℝ)*(x 3) + (-1/15:ℝ)*(x 4) + (-1/15:ℝ)*(x 5) + (-1/15:ℝ)*(x 6) + (-1/15:ℝ)*(x 7) + (-1/15:ℝ)*(x 8) + (-1/15:ℝ)*(x 9) + (-1/15:ℝ)*(x 10) + (-1/15:ℝ)*(x 11) + (-1/15:ℝ)*(x 12) + (-1/15:ℝ)*(x 13) + (-1/15:ℝ)*(x 14) + (g 12)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 12 (by decide) (by simp)
    change g 12≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row127:(-1/15:ℝ)*(x 0) + (-1/15:ℝ)*(x 1) + (-1/15:ℝ)*(x 2) + (-1/15:ℝ)*(x 3) + (-1/15:ℝ)*(x 4) + (-1/15:ℝ)*(x 5) + (-1/15:ℝ)*(x 6) + (-1/15:ℝ)*(x 7) + (-1/15:ℝ)*(x 8) + (-1/15:ℝ)*(x 9) + (-1/15:ℝ)*(x 10) + (-1/15:ℝ)*(x 11) + (-1/15:ℝ)*(x 12) + (-1/15:ℝ)*(x 13) + (-1/15:ℝ)*(x 14) + (g 13)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 13 (by decide) (by simp)
    change g 13≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row129:(-1/15:ℝ)*(x 0) + (-1/15:ℝ)*(x 1) + (-1/15:ℝ)*(x 2) + (-1/15:ℝ)*(x 3) + (-1/15:ℝ)*(x 4) + (-1/15:ℝ)*(x 5) + (-1/15:ℝ)*(x 6) + (-1/15:ℝ)*(x 7) + (-1/15:ℝ)*(x 8) + (-1/15:ℝ)*(x 9) + (-1/15:ℝ)*(x 10) + (-1/15:ℝ)*(x 11) + (-1/15:ℝ)*(x 12) + (-1/15:ℝ)*(x 13) + (-1/15:ℝ)*(x 14) + (g 14)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 14 (by decide) (by simp)
    change g 14≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row131:(-1/15:ℝ)*(x 0) + (-1/15:ℝ)*(x 1) + (-1/15:ℝ)*(x 2) + (-1/15:ℝ)*(x 3) + (-1/15:ℝ)*(x 4) + (-1/15:ℝ)*(x 5) + (-1/15:ℝ)*(x 6) + (-1/15:ℝ)*(x 7) + (-1/15:ℝ)*(x 8) + (-1/15:ℝ)*(x 9) + (-1/15:ℝ)*(x 10) + (-1/15:ℝ)*(x 11) + (-1/15:ℝ)*(x 12) + (-1/15:ℝ)*(x 13) + (-1/15:ℝ)*(x 14) + (g 15)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 15 (by decide) (by simp)
    change g 15≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have cert:=avg_active_15_dual B (F B) (F 0) x y g row0 row3 row6 row10 row14 row19 row21 row24 row27 row31 row35 row38 row42 row43 row45 row52 row55 row56 row57 row64 row66 row71 row73 row78 row80 row85 row87 row92 row94 row99 row101 row104 row106 row108 row109 row110 row111 row113 row115 row117 row119 row121 row123 row125 row127 row129 row131
  have E:=averaged_E_sum M muB 15 (by simp)
  have D:=averaged_D_sum M hF muB bounds 15 (by simp)
  have eFull:subsetAvg (univ:Finset (Fin 15)) 15 (subsetE M)=subsetE M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 15)) (subsetE M)
  have dFull:subsetAvg (univ:Finset (Fin 15)) 15 (subsetD M)=subsetD M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 15)) (subsetD M)
  rw [eFull] at E
  rw [dFull] at D
  change subsetE M univ=∑ j∈range 15,v (j+1) at E
  change subsetD M univ=∑ j∈range 15,g (j+1) at D
  simp only [sum_range_succ,sum_range_zero,zero_add] at E D
  rw [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] at E
  unfold subsetE base at E
  unfold subsetD at D
  norm_num at E D
  linarith only [E,D,cert]

#print axioms avg_active_15_dual
#print axioms average_exact_active_15_sorted
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

theorem active_15_exact_bound (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)(card:S.card=15)
    (active:∀ i∈S,B≤F (c i)):
    1597*M.RB S≤1624*M.HB S:=by
  obtain ⟨v,hv,sort⟩:=descending_enumeration c 15 S card
  have vu:(univ:Finset (Fin 15)).map v⊆U:=by rw [hv]; exact hs
  let Q:=restrictRecurrences M v vu
  have vb:∀ i∈(univ:Finset (Fin 15)),((c∘v) i:ℝ)≤B:=by
    intro i hi
    apply bounds (v i);apply hs
    rw [←hv];exact mem_map.mpr ⟨i,hi,rfl⟩
  have va:∀ i:Fin 15, B≤F ((c∘v) i):=by
    intro i;apply active (v i);rw [←hv];exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have H:=average_exact_active_15_sorted Q hF muB vb va sort
  change 1597*M.RB (univ.map v)≤1624*M.HB (univ.map v) at H
  rwa [hv] at H

theorem active_15_pruned_bound (M:Recurrences F c B U)(hF:StageShape F)
    (B0:0≤B)(bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)
    (card:(activeSet F B c S).card=15):
    1597*M.RB S≤1624*M.HB S:=by
  rcases le_or_gt B (F 0) with h|h
  · have E:=high_mean_full_eq M hF h bounds S hs
    have H:=B0.trans (hb_ge M hF S hs)
    linarith only [E,H]
  · have R:=rb_eq_prune M hF S hs
    have H:=hb_ge_prune M hF bounds S hs
    have A:=active_15_exact_bound M hF h.le bounds (activeSet F B c S) ((active_subset S).trans hs) card
      (fun i hi=>(active_mem S i).mp hi |>.2)
    linarith only [R,H,A]

theorem actual_integrable_15_active {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x→(c i:ℝ)≤(c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let G:=oneRandomStages F c x
    (activeSet F B c U).card=15 → 1597*revealedOrder G≤1624*hiddenOrder G:=by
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
  have H:=active_15_pruned_bound Q shape (NNReal.coe_nonneg _) ub U Subset.rfl card
  change 1597*revTest G id (insert b (insert x U))≤1624*hidSet G (insert b (insert x U)) at H
  have E:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by
    ext i; simp [U];tauto
  rw [E] at H
  change 1597*revealedOrder G≤1624*hiddenOrder G
  simpa [revTest,hidSet,revealedOrder,hiddenOrder] using H

#print axioms active_15_exact_bound
#print axioms active_15_pruned_bound
#print axioms actual_integrable_15_active


end
end HeterogeneousSure
end OrderValue
