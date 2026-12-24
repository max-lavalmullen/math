import MathProofs.OrderValueActiveCounts.AverageActiveRecurrences
import MathProofs.OrderValueActiveCounts.SortedRecurrences
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0

/-- Rational finite-dimensional dual; abstract variables avoid
unfolding the stopping recurrences in the algebraic proof. -/
theorem avg_active_11_dual (B C μ:ℝ)(x y:Fin 11→ℝ)(g:ℕ→ℝ)
    (row0:-1*μ + (x 0) + (y 0)≤0)
    (row1:-1*B + μ + (x 0)≤0)
    (row5:(x 0) + -1*(x 1)≤0)
    (row7:-1*μ + (x 1) + (y 1)≤0)
    (row12:(x 1) + -1*(x 2)≤0)
    (row14:-1*μ + (x 2) + (y 2)≤0)
    (row17:-1*C + 3*(x 2) + 2*(y 2)≤0)
    (row20:-1*(y 2) + (y 3)≤0)
    (row24:-1*C + 3*(x 3) + 2*(y 3)≤0)
    (row27:-1*(y 3) + (y 4)≤0)
    (row31:-1*C + 3*(x 4) + 2*(y 4)≤0)
    (row36:-1*B + μ + (x 5)≤0)
    (row38:-1*C + 3*(x 5) + 2*(y 5)≤0)
    (row43:-1*B + μ + (x 6)≤0)
    (row45:-1*C + 3*(x 6) + 2*(y 6)≤0)
    (row50:-1*B + μ + (x 7)≤0)
    (row52:-1*C + 3*(x 7) + 2*(y 7)≤0)
    (row56:-1*μ + (x 8) + (y 8)≤0)
    (row57:-1*B + μ + (x 8)≤0)
    (row64:-1*B + μ + (x 9)≤0)
    (row66:-1*C + 3*(x 9) + 2*(y 9)≤0)
    (row70:-1*μ + (x 10) + (y 10)≤0)
    (row71:-1*B + μ + (x 10)≤0)
    (row76:(-1/11:ℝ)*(y 0) + (-1/11:ℝ)*(y 1) + (-1/11:ℝ)*(y 2) + (-1/11:ℝ)*(y 3) + (-1/11:ℝ)*(y 4) + (-1/11:ℝ)*(y 5) + (-1/11:ℝ)*(y 6) + (-1/11:ℝ)*(y 7) + (-1/11:ℝ)*(y 8) + (-1/11:ℝ)*(y 9) + (-1/11:ℝ)*(y 10) + (g 1)≤0)
    (row78:(-3/11:ℝ)*(y 0) + (-14/55:ℝ)*(y 1) + (-13/55:ℝ)*(y 2) + (-12/55:ℝ)*(y 3) + (-1/5:ℝ)*(y 4) + (-2/11:ℝ)*(y 5) + (-9/55:ℝ)*(y 6) + (-8/55:ℝ)*(y 7) + (-7/55:ℝ)*(y 8) + (-6/55:ℝ)*(y 9) + (-1/11:ℝ)*(y 10) + (g 2)≤0)
    (row80:(-6/11:ℝ)*(y 0) + (-26/55:ℝ)*(y 1) + (-67/165:ℝ)*(y 2) + (-19/55:ℝ)*(y 3) + (-16/55:ℝ)*(y 4) + (-8/33:ℝ)*(y 5) + (-1/5:ℝ)*(y 6) + (-9/55:ℝ)*(y 7) + (-2/15:ℝ)*(y 8) + (-6/55:ℝ)*(y 9) + (-1/11:ℝ)*(y 10) + (g 3)≤0)
    (row81:(-1/11:ℝ)*(x 0) + (-1/11:ℝ)*(x 1) + (-1/11:ℝ)*(x 2) + (-1/11:ℝ)*(x 3) + (-1/11:ℝ)*(x 4) + (-1/11:ℝ)*(x 5) + (-1/11:ℝ)*(x 6) + (-1/11:ℝ)*(x 7) + (-1/11:ℝ)*(x 8) + (-1/11:ℝ)*(x 9) + (-1/11:ℝ)*(x 10) + (g 4)≤0)
    (row82:(-10/11:ℝ)*(y 0) + (-8/11:ℝ)*(y 1) + (-19/33:ℝ)*(y 2) + (-149/330:ℝ)*(y 3) + (-58/165:ℝ)*(y 4) + (-3/11:ℝ)*(y 5) + (-7/33:ℝ)*(y 6) + (-1/6:ℝ)*(y 7) + (-2/15:ℝ)*(y 8) + (-6/55:ℝ)*(y 9) + (-1/11:ℝ)*(y 10) + (g 4)≤0)
    (row83:(-1/11:ℝ)*(x 0) + (-1/11:ℝ)*(x 1) + (-1/11:ℝ)*(x 2) + (-1/11:ℝ)*(x 3) + (-1/11:ℝ)*(x 4) + (-1/11:ℝ)*(x 5) + (-1/11:ℝ)*(x 6) + (-1/11:ℝ)*(x 7) + (-1/11:ℝ)*(x 8) + (-1/11:ℝ)*(x 9) + (-1/11:ℝ)*(x 10) + (g 5)≤0)
    (row85:(-1/11:ℝ)*(x 0) + (-1/11:ℝ)*(x 1) + (-1/11:ℝ)*(x 2) + (-1/11:ℝ)*(x 3) + (-1/11:ℝ)*(x 4) + (-1/11:ℝ)*(x 5) + (-1/11:ℝ)*(x 6) + (-1/11:ℝ)*(x 7) + (-1/11:ℝ)*(x 8) + (-1/11:ℝ)*(x 9) + (-1/11:ℝ)*(x 10) + (g 6)≤0)
    (row87:(-1/11:ℝ)*(x 0) + (-1/11:ℝ)*(x 1) + (-1/11:ℝ)*(x 2) + (-1/11:ℝ)*(x 3) + (-1/11:ℝ)*(x 4) + (-1/11:ℝ)*(x 5) + (-1/11:ℝ)*(x 6) + (-1/11:ℝ)*(x 7) + (-1/11:ℝ)*(x 8) + (-1/11:ℝ)*(x 9) + (-1/11:ℝ)*(x 10) + (g 7)≤0)
    (row89:(-1/11:ℝ)*(x 0) + (-1/11:ℝ)*(x 1) + (-1/11:ℝ)*(x 2) + (-1/11:ℝ)*(x 3) + (-1/11:ℝ)*(x 4) + (-1/11:ℝ)*(x 5) + (-1/11:ℝ)*(x 6) + (-1/11:ℝ)*(x 7) + (-1/11:ℝ)*(x 8) + (-1/11:ℝ)*(x 9) + (-1/11:ℝ)*(x 10) + (g 8)≤0)
    (row91:(-1/11:ℝ)*(x 0) + (-1/11:ℝ)*(x 1) + (-1/11:ℝ)*(x 2) + (-1/11:ℝ)*(x 3) + (-1/11:ℝ)*(x 4) + (-1/11:ℝ)*(x 5) + (-1/11:ℝ)*(x 6) + (-1/11:ℝ)*(x 7) + (-1/11:ℝ)*(x 8) + (-1/11:ℝ)*(x 9) + (-1/11:ℝ)*(x 10) + (g 9)≤0)
    (row93:(-1/11:ℝ)*(x 0) + (-1/11:ℝ)*(x 1) + (-1/11:ℝ)*(x 2) + (-1/11:ℝ)*(x 3) + (-1/11:ℝ)*(x 4) + (-1/11:ℝ)*(x 5) + (-1/11:ℝ)*(x 6) + (-1/11:ℝ)*(x 7) + (-1/11:ℝ)*(x 8) + (-1/11:ℝ)*(x 9) + (-1/11:ℝ)*(x 10) + (g 10)≤0)
    (row95:(-1/11:ℝ)*(x 0) + (-1/11:ℝ)*(x 1) + (-1/11:ℝ)*(x 2) + (-1/11:ℝ)*(x 3) + (-1/11:ℝ)*(x 4) + (-1/11:ℝ)*(x 5) + (-1/11:ℝ)*(x 6) + (-1/11:ℝ)*(x 7) + (-1/11:ℝ)*(x 8) + (-1/11:ℝ)*(x 9) + (-1/11:ℝ)*(x 10) + (g 11)≤0)
    : (-19/1860:ℝ)*B + (-19/1860:ℝ)*C + (-19/5580:ℝ)*(y 0) + (-19/11160:ℝ)*(y 1) + (-19/18600:ℝ)*(y 2) + (-19/27900:ℝ)*(y 3) + (-19/39060:ℝ)*(y 4) + (-19/52080:ℝ)*(y 5) + (-19/66960:ℝ)*(y 6) + (-19/83700:ℝ)*(y 7) + (-19/102300:ℝ)*(y 8) + (-19/122760:ℝ)*(y 9) + (-19/145080:ℝ)*(y 10) + (1/156:ℝ)*(g 1) + (1/156:ℝ)*(g 2) + (1/156:ℝ)*(g 3) + (1/156:ℝ)*(g 4) + (1/156:ℝ)*(g 5) + (1/156:ℝ)*(g 6) + (1/156:ℝ)*(g 7) + (1/156:ℝ)*(g 8) + (1/156:ℝ)*(g 9) + (1/156:ℝ)*(g 10) + (1/156:ℝ)*(g 11)≤0:=by
    linear_combination (2083/797940:ℝ)*row0 + (1657/1801800:ℝ)*row1 + (62173/55855800:ℝ)*row5 + (5893/1595880:ℝ)*row7 + (28817/13963950:ℝ)*row12 + (721/3989700:ℝ)*row14 + (30377/13963950:ℝ)*row17 + (13649/18618600:ℝ)*row20 + (19/12276:ℝ)*row24 + (1231/5585580:ℝ)*row27 + (19/12276:ℝ)*row31 + (757/4964960:ℝ)*row36 + (66889/44684640:ℝ)*row38 + (367/580320:ℝ)*row43 + (25603/19150560:ℝ)*row45 + (43/39600:ℝ)*row50 + (397/334800:ℝ)*row52 + (643/306900:ℝ)*row56 + (391/153450:ℝ)*row57 + (51/27280:ℝ)*row64 + (227/245520:ℝ)*row66 + (2611/1595880:ℝ)*row70 + (4799/1595880:ℝ)*row71 + (1/156:ℝ)*row76 + (1/156:ℝ)*row78 + (1/156:ℝ)*row80 + (5/806:ℝ)*row81 + (1/4836:ℝ)*row82 + (1/156:ℝ)*row83 + (1/156:ℝ)*row85 + (1/156:ℝ)*row87 + (1/156:ℝ)*row89 + (1/156:ℝ)*row91 + (1/156:ℝ)*row93 + (1/156:ℝ)*row95

/-- Same sharp bound from subset-cardinality averages. -/
theorem average_exact_active_11_sorted {F:ℝ→ℝ}{c:Fin 11→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 11)),(c i:ℝ)≤B)
    (act:∀ i:Fin 11, B≤F (c i))(sorted:Antitone c):
    911*M.RB univ≤930*M.HB univ:=by
  let x:Fin 11→ℝ:=fun i=>deficit F B (c i)
  let y:Fin 11→ℝ:=fun i=>surplus F B (c i)
  let g:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetG M)
  let v:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetV M)
  have v0:v 0=0:=by
    simp [v,subsetAvg_zero,subsetV_empty M muB]
  have enum:(univ:Finset (Fin 11))=({0,1,2,3,4,5,6,7,8,9,10}:Finset (Fin 11)):=by decide
  have w1:subsetAvg (univ:Finset (Fin 11)) 1 (fun T=>F (top c T)-B)=(1/11:ℝ)*(y 0) + (1/11:ℝ)*(y 1) + (1/11:ℝ)*(y 2) + (1/11:ℝ)*(y 3) + (1/11:ℝ)*(y 4) + (1/11:ℝ)*(y 5) + (1/11:ℝ)*(y 6) + (1/11:ℝ)*(y 7) + (1/11:ℝ)*(y 8) + (1/11:ℝ)*(y 9) + (1/11:ℝ)*(y 10):=by
    rw [averaged_rank_max c sorted F B 0]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 11)∉({1,2,3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (1:Fin 11)∉({2,3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (2:Fin 11)∉({3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (3:Fin 11)∉({4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (4:Fin 11)∉({5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (5:Fin 11)∉({6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (6:Fin 11)∉({7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (7:Fin 11)∉({8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (8:Fin 11)∉({9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (9:Fin 11)∉({10}:Finset (Fin 11))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v1:v 1=(1/11:ℝ)*(y 0) + (1/11:ℝ)*(y 1) + (1/11:ℝ)*(y 2) + (1/11:ℝ)*(y 3) + (1/11:ℝ)*(y 4) + (1/11:ℝ)*(y 5) + (1/11:ℝ)*(y 6) + (1/11:ℝ)*(y 7) + (1/11:ℝ)*(y 8) + (1/11:ℝ)*(y 9) + (1/11:ℝ)*(y 10):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 0 (by simp)
    change v 1=subsetAvg univ 1 (fun T=>F (top c T)-B)+v 0 at H
    linarith only [H,w1,v0]
  have w2:subsetAvg (univ:Finset (Fin 11)) 2 (fun T=>F (top c T)-B)=(2/11:ℝ)*(y 0) + (9/55:ℝ)*(y 1) + (8/55:ℝ)*(y 2) + (7/55:ℝ)*(y 3) + (6/55:ℝ)*(y 4) + (1/11:ℝ)*(y 5) + (4/55:ℝ)*(y 6) + (3/55:ℝ)*(y 7) + (2/55:ℝ)*(y 8) + (1/55:ℝ)*(y 9):=by
    rw [averaged_rank_max c sorted F B 1]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 11)∉({1,2,3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (1:Fin 11)∉({2,3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (2:Fin 11)∉({3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (3:Fin 11)∉({4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (4:Fin 11)∉({5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (5:Fin 11)∉({6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (6:Fin 11)∉({7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (7:Fin 11)∉({8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (8:Fin 11)∉({9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (9:Fin 11)∉({10}:Finset (Fin 11))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v2:v 2=(3/11:ℝ)*(y 0) + (14/55:ℝ)*(y 1) + (13/55:ℝ)*(y 2) + (12/55:ℝ)*(y 3) + (1/5:ℝ)*(y 4) + (2/11:ℝ)*(y 5) + (9/55:ℝ)*(y 6) + (8/55:ℝ)*(y 7) + (7/55:ℝ)*(y 8) + (6/55:ℝ)*(y 9) + (1/11:ℝ)*(y 10):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 1 (by simp)
    change v 2=subsetAvg univ 2 (fun T=>F (top c T)-B)+v 1 at H
    linarith only [H,w2,v1]
  have w3:subsetAvg (univ:Finset (Fin 11)) 3 (fun T=>F (top c T)-B)=(3/11:ℝ)*(y 0) + (12/55:ℝ)*(y 1) + (28/165:ℝ)*(y 2) + (7/55:ℝ)*(y 3) + (1/11:ℝ)*(y 4) + (2/33:ℝ)*(y 5) + (2/55:ℝ)*(y 6) + (1/55:ℝ)*(y 7) + (1/165:ℝ)*(y 8):=by
    rw [averaged_rank_max c sorted F B 2]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 11)∉({1,2,3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (1:Fin 11)∉({2,3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (2:Fin 11)∉({3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (3:Fin 11)∉({4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (4:Fin 11)∉({5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (5:Fin 11)∉({6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (6:Fin 11)∉({7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (7:Fin 11)∉({8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (8:Fin 11)∉({9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (9:Fin 11)∉({10}:Finset (Fin 11))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v3:v 3=(6/11:ℝ)*(y 0) + (26/55:ℝ)*(y 1) + (67/165:ℝ)*(y 2) + (19/55:ℝ)*(y 3) + (16/55:ℝ)*(y 4) + (8/33:ℝ)*(y 5) + (1/5:ℝ)*(y 6) + (9/55:ℝ)*(y 7) + (2/15:ℝ)*(y 8) + (6/55:ℝ)*(y 9) + (1/11:ℝ)*(y 10):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 2 (by simp)
    change v 3=subsetAvg univ 3 (fun T=>F (top c T)-B)+v 2 at H
    linarith only [H,w3,v2]
  have w4:subsetAvg (univ:Finset (Fin 11)) 4 (fun T=>F (top c T)-B)=(4/11:ℝ)*(y 0) + (14/55:ℝ)*(y 1) + (28/165:ℝ)*(y 2) + (7/66:ℝ)*(y 3) + (2/33:ℝ)*(y 4) + (1/33:ℝ)*(y 5) + (2/165:ℝ)*(y 6) + (1/330:ℝ)*(y 7):=by
    rw [averaged_rank_max c sorted F B 3]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 11)∉({1,2,3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (1:Fin 11)∉({2,3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (2:Fin 11)∉({3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (3:Fin 11)∉({4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (4:Fin 11)∉({5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (5:Fin 11)∉({6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (6:Fin 11)∉({7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (7:Fin 11)∉({8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (8:Fin 11)∉({9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (9:Fin 11)∉({10}:Finset (Fin 11))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v4:v 4=(10/11:ℝ)*(y 0) + (8/11:ℝ)*(y 1) + (19/33:ℝ)*(y 2) + (149/330:ℝ)*(y 3) + (58/165:ℝ)*(y 4) + (3/11:ℝ)*(y 5) + (7/33:ℝ)*(y 6) + (1/6:ℝ)*(y 7) + (2/15:ℝ)*(y 8) + (6/55:ℝ)*(y 9) + (1/11:ℝ)*(y 10):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 3 (by simp)
    change v 4=subsetAvg univ 4 (fun T=>F (top c T)-B)+v 3 at H
    linarith only [H,w4,v3]
  have w5:subsetAvg (univ:Finset (Fin 11)) 5 (fun T=>F (top c T)-B)=(5/11:ℝ)*(y 0) + (3/11:ℝ)*(y 1) + (5/33:ℝ)*(y 2) + (5/66:ℝ)*(y 3) + (5/154:ℝ)*(y 4) + (5/462:ℝ)*(y 5) + (1/462:ℝ)*(y 6):=by
    rw [averaged_rank_max c sorted F B 4]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 11)∉({1,2,3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (1:Fin 11)∉({2,3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (2:Fin 11)∉({3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (3:Fin 11)∉({4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (4:Fin 11)∉({5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (5:Fin 11)∉({6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (6:Fin 11)∉({7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (7:Fin 11)∉({8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (8:Fin 11)∉({9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (9:Fin 11)∉({10}:Finset (Fin 11))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v5:v 5=(15/11:ℝ)*(y 0) + (y 1) + (8/11:ℝ)*(y 2) + (29/55:ℝ)*(y 3) + (887/2310:ℝ)*(y 4) + (131/462:ℝ)*(y 5) + (3/14:ℝ)*(y 6) + (1/6:ℝ)*(y 7) + (2/15:ℝ)*(y 8) + (6/55:ℝ)*(y 9) + (1/11:ℝ)*(y 10):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 4 (by simp)
    change v 5=subsetAvg univ 5 (fun T=>F (top c T)-B)+v 4 at H
    linarith only [H,w5,v4]
  have w6:subsetAvg (univ:Finset (Fin 11)) 6 (fun T=>F (top c T)-B)=(6/11:ℝ)*(y 0) + (3/11:ℝ)*(y 1) + (4/33:ℝ)*(y 2) + (1/22:ℝ)*(y 3) + (1/77:ℝ)*(y 4) + (1/462:ℝ)*(y 5):=by
    rw [averaged_rank_max c sorted F B 5]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 11)∉({1,2,3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (1:Fin 11)∉({2,3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (2:Fin 11)∉({3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (3:Fin 11)∉({4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (4:Fin 11)∉({5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (5:Fin 11)∉({6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (6:Fin 11)∉({7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (7:Fin 11)∉({8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (8:Fin 11)∉({9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (9:Fin 11)∉({10}:Finset (Fin 11))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v6:v 6=(21/11:ℝ)*(y 0) + (14/11:ℝ)*(y 1) + (28/33:ℝ)*(y 2) + (63/110:ℝ)*(y 3) + (131/330:ℝ)*(y 4) + (2/7:ℝ)*(y 5) + (3/14:ℝ)*(y 6) + (1/6:ℝ)*(y 7) + (2/15:ℝ)*(y 8) + (6/55:ℝ)*(y 9) + (1/11:ℝ)*(y 10):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 5 (by simp)
    change v 6=subsetAvg univ 6 (fun T=>F (top c T)-B)+v 5 at H
    linarith only [H,w6,v5]
  have w7:subsetAvg (univ:Finset (Fin 11)) 7 (fun T=>F (top c T)-B)=(7/11:ℝ)*(y 0) + (14/55:ℝ)*(y 1) + (14/165:ℝ)*(y 2) + (7/330:ℝ)*(y 3) + (1/330:ℝ)*(y 4):=by
    rw [averaged_rank_max c sorted F B 6]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 11)∉({1,2,3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (1:Fin 11)∉({2,3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (2:Fin 11)∉({3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (3:Fin 11)∉({4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (4:Fin 11)∉({5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (5:Fin 11)∉({6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (6:Fin 11)∉({7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (7:Fin 11)∉({8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (8:Fin 11)∉({9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (9:Fin 11)∉({10}:Finset (Fin 11))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v7:v 7=(28/11:ℝ)*(y 0) + (84/55:ℝ)*(y 1) + (14/15:ℝ)*(y 2) + (98/165:ℝ)*(y 3) + (2/5:ℝ)*(y 4) + (2/7:ℝ)*(y 5) + (3/14:ℝ)*(y 6) + (1/6:ℝ)*(y 7) + (2/15:ℝ)*(y 8) + (6/55:ℝ)*(y 9) + (1/11:ℝ)*(y 10):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 6 (by simp)
    change v 7=subsetAvg univ 7 (fun T=>F (top c T)-B)+v 6 at H
    linarith only [H,w7,v6]
  have w8:subsetAvg (univ:Finset (Fin 11)) 8 (fun T=>F (top c T)-B)=(8/11:ℝ)*(y 0) + (12/55:ℝ)*(y 1) + (8/165:ℝ)*(y 2) + (1/165:ℝ)*(y 3):=by
    rw [averaged_rank_max c sorted F B 7]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 11)∉({1,2,3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (1:Fin 11)∉({2,3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (2:Fin 11)∉({3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (3:Fin 11)∉({4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (4:Fin 11)∉({5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (5:Fin 11)∉({6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (6:Fin 11)∉({7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (7:Fin 11)∉({8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (8:Fin 11)∉({9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (9:Fin 11)∉({10}:Finset (Fin 11))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v8:v 8=(36/11:ℝ)*(y 0) + (96/55:ℝ)*(y 1) + (54/55:ℝ)*(y 2) + (3/5:ℝ)*(y 3) + (2/5:ℝ)*(y 4) + (2/7:ℝ)*(y 5) + (3/14:ℝ)*(y 6) + (1/6:ℝ)*(y 7) + (2/15:ℝ)*(y 8) + (6/55:ℝ)*(y 9) + (1/11:ℝ)*(y 10):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 7 (by simp)
    change v 8=subsetAvg univ 8 (fun T=>F (top c T)-B)+v 7 at H
    linarith only [H,w8,v7]
  have w9:subsetAvg (univ:Finset (Fin 11)) 9 (fun T=>F (top c T)-B)=(9/11:ℝ)*(y 0) + (9/55:ℝ)*(y 1) + (1/55:ℝ)*(y 2):=by
    rw [averaged_rank_max c sorted F B 8]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 11)∉({1,2,3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (1:Fin 11)∉({2,3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (2:Fin 11)∉({3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (3:Fin 11)∉({4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (4:Fin 11)∉({5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (5:Fin 11)∉({6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (6:Fin 11)∉({7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (7:Fin 11)∉({8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (8:Fin 11)∉({9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (9:Fin 11)∉({10}:Finset (Fin 11))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v9:v 9=(45/11:ℝ)*(y 0) + (21/11:ℝ)*(y 1) + (y 2) + (3/5:ℝ)*(y 3) + (2/5:ℝ)*(y 4) + (2/7:ℝ)*(y 5) + (3/14:ℝ)*(y 6) + (1/6:ℝ)*(y 7) + (2/15:ℝ)*(y 8) + (6/55:ℝ)*(y 9) + (1/11:ℝ)*(y 10):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 8 (by simp)
    change v 9=subsetAvg univ 9 (fun T=>F (top c T)-B)+v 8 at H
    linarith only [H,w9,v8]
  have w10:subsetAvg (univ:Finset (Fin 11)) 10 (fun T=>F (top c T)-B)=(10/11:ℝ)*(y 0) + (1/11:ℝ)*(y 1):=by
    rw [averaged_rank_max c sorted F B 9]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 11)∉({1,2,3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (1:Fin 11)∉({2,3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (2:Fin 11)∉({3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (3:Fin 11)∉({4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (4:Fin 11)∉({5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (5:Fin 11)∉({6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (6:Fin 11)∉({7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (7:Fin 11)∉({8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (8:Fin 11)∉({9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (9:Fin 11)∉({10}:Finset (Fin 11))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v10:v 10=5*(y 0) + 2*(y 1) + (y 2) + (3/5:ℝ)*(y 3) + (2/5:ℝ)*(y 4) + (2/7:ℝ)*(y 5) + (3/14:ℝ)*(y 6) + (1/6:ℝ)*(y 7) + (2/15:ℝ)*(y 8) + (6/55:ℝ)*(y 9) + (1/11:ℝ)*(y 10):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 9 (by simp)
    change v 10=subsetAvg univ 10 (fun T=>F (top c T)-B)+v 9 at H
    linarith only [H,w10,v9]
  have w11:subsetAvg (univ:Finset (Fin 11)) 11 (fun T=>F (top c T)-B)=(y 0):=by
    rw [averaged_rank_max c sorted F B 10]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 11)∉({1,2,3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (1:Fin 11)∉({2,3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (2:Fin 11)∉({3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (3:Fin 11)∉({4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (4:Fin 11)∉({5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (5:Fin 11)∉({6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (6:Fin 11)∉({7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (7:Fin 11)∉({8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (8:Fin 11)∉({9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (9:Fin 11)∉({10}:Finset (Fin 11))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v11:v 11=6*(y 0) + 2*(y 1) + (y 2) + (3/5:ℝ)*(y 3) + (2/5:ℝ)*(y 4) + (2/7:ℝ)*(y 5) + (3/14:ℝ)*(y 6) + (1/6:ℝ)*(y 7) + (2/15:ℝ)*(y 8) + (6/55:ℝ)*(y 9) + (1/11:ℝ)*(y 10):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 10 (by simp)
    change v 11=subsetAvg univ 11 (fun T=>F (top c T)-B)+v 10 at H
    linarith only [H,w11,v10]
  have row0:-1*(F 0) + (x 0) + (y 0)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 0))]
  have row1:-1*B + (F 0) + (x 0)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 0:ℝ)]
  have row5:(x 0) + -1*(x 1)≤0:=by
    have Q:(c 1:ℝ)≤c 0:=by exact_mod_cast sorted (by decide : (0:Fin 11)≤1)
    dsimp [x,deficit]
    linarith only [max_le_max_right (F 0) Q]
  have row7:-1*(F 0) + (x 1) + (y 1)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 1))]
  have row12:(x 1) + -1*(x 2)≤0:=by
    have Q:(c 2:ℝ)≤c 1:=by exact_mod_cast sorted (by decide : (1:Fin 11)≤2)
    dsimp [x,deficit]
    linarith only [max_le_max_right (F 0) Q]
  have row14:-1*(F 0) + (x 2) + (y 2)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 2))]
  have row17:-1*(F B) + 3*(x 2) + 2*(y 2)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 2)) (bounds 2 (mem_univ _)) muB (act 2)).2.2.2]
  have row20:-1*(y 2) + (y 3)≤0:=by
    have Q:(c 3:ℝ)≤c 2:=by exact_mod_cast sorted (by decide : (2:Fin 11)≤3)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row24:-1*(F B) + 3*(x 3) + 2*(y 3)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 3)) (bounds 3 (mem_univ _)) muB (act 3)).2.2.2]
  have row27:-1*(y 3) + (y 4)≤0:=by
    have Q:(c 4:ℝ)≤c 3:=by exact_mod_cast sorted (by decide : (3:Fin 11)≤4)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row31:-1*(F B) + 3*(x 4) + 2*(y 4)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 4)) (bounds 4 (mem_univ _)) muB (act 4)).2.2.2]
  have row36:-1*B + (F 0) + (x 5)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 5:ℝ)]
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
  have row70:-1*(F 0) + (x 10) + (y 10)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 10))]
  have row71:-1*B + (F 0) + (x 10)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 10:ℝ)]
  have avgX:xAvg F B c univ=(1/11:ℝ)*(x 0) + (1/11:ℝ)*(x 1) + (1/11:ℝ)*(x 2) + (1/11:ℝ)*(x 3) + (1/11:ℝ)*(x 4) + (1/11:ℝ)*(x 5) + (1/11:ℝ)*(x 6) + (1/11:ℝ)*(x 7) + (1/11:ℝ)*(x 8) + (1/11:ℝ)*(x 9) + (1/11:ℝ)*(x 10):=by
    unfold xAvg average
    simp only [card_univ,Fintype.card_fin]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 11)∉({1,2,3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (1:Fin 11)∉({2,3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (2:Fin 11)∉({3,4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (3:Fin 11)∉({4,5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (4:Fin 11)∉({5,6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (5:Fin 11)∉({6,7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (6:Fin 11)∉({7,8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (7:Fin 11)∉({8,9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (8:Fin 11)∉({9,10}:Finset (Fin 11))),Finset.sum_insert (by decide : (9:Fin 11)∉({10}:Finset (Fin 11))),Finset.sum_singleton]
    norm_num [x] <;> ring
  have row76:(-1/11:ℝ)*(y 0) + (-1/11:ℝ)*(y 1) + (-1/11:ℝ)*(y 2) + (-1/11:ℝ)*(y 3) + (-1/11:ℝ)*(y 4) + (-1/11:ℝ)*(y 5) + (-1/11:ℝ)*(y 6) + (-1/11:ℝ)*(y 7) + (-1/11:ℝ)*(y 8) + (-1/11:ℝ)*(y 9) + (-1/11:ℝ)*(y 10) + (g 1)≤0:=by
    have A:=averaged_G_le_V M 1
    change g 1≤v 1 at A
    rw [v1] at A
    linarith only [A]
  have row78:(-3/11:ℝ)*(y 0) + (-14/55:ℝ)*(y 1) + (-13/55:ℝ)*(y 2) + (-12/55:ℝ)*(y 3) + (-1/5:ℝ)*(y 4) + (-2/11:ℝ)*(y 5) + (-9/55:ℝ)*(y 6) + (-8/55:ℝ)*(y 7) + (-7/55:ℝ)*(y 8) + (-6/55:ℝ)*(y 9) + (-1/11:ℝ)*(y 10) + (g 2)≤0:=by
    have A:=averaged_G_le_V M 2
    change g 2≤v 2 at A
    rw [v2] at A
    linarith only [A]
  have row80:(-6/11:ℝ)*(y 0) + (-26/55:ℝ)*(y 1) + (-67/165:ℝ)*(y 2) + (-19/55:ℝ)*(y 3) + (-16/55:ℝ)*(y 4) + (-8/33:ℝ)*(y 5) + (-1/5:ℝ)*(y 6) + (-9/55:ℝ)*(y 7) + (-2/15:ℝ)*(y 8) + (-6/55:ℝ)*(y 9) + (-1/11:ℝ)*(y 10) + (g 3)≤0:=by
    have A:=averaged_G_le_V M 3
    change g 3≤v 3 at A
    rw [v3] at A
    linarith only [A]
  have row81:(-1/11:ℝ)*(x 0) + (-1/11:ℝ)*(x 1) + (-1/11:ℝ)*(x 2) + (-1/11:ℝ)*(x 3) + (-1/11:ℝ)*(x 4) + (-1/11:ℝ)*(x 5) + (-1/11:ℝ)*(x 6) + (-1/11:ℝ)*(x 7) + (-1/11:ℝ)*(x 8) + (-1/11:ℝ)*(x 9) + (-1/11:ℝ)*(x 10) + (g 4)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 4 (by decide) (by simp)
    change g 4≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row82:(-10/11:ℝ)*(y 0) + (-8/11:ℝ)*(y 1) + (-19/33:ℝ)*(y 2) + (-149/330:ℝ)*(y 3) + (-58/165:ℝ)*(y 4) + (-3/11:ℝ)*(y 5) + (-7/33:ℝ)*(y 6) + (-1/6:ℝ)*(y 7) + (-2/15:ℝ)*(y 8) + (-6/55:ℝ)*(y 9) + (-1/11:ℝ)*(y 10) + (g 4)≤0:=by
    have A:=averaged_G_le_V M 4
    change g 4≤v 4 at A
    rw [v4] at A
    linarith only [A]
  have row83:(-1/11:ℝ)*(x 0) + (-1/11:ℝ)*(x 1) + (-1/11:ℝ)*(x 2) + (-1/11:ℝ)*(x 3) + (-1/11:ℝ)*(x 4) + (-1/11:ℝ)*(x 5) + (-1/11:ℝ)*(x 6) + (-1/11:ℝ)*(x 7) + (-1/11:ℝ)*(x 8) + (-1/11:ℝ)*(x 9) + (-1/11:ℝ)*(x 10) + (g 5)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 5 (by decide) (by simp)
    change g 5≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row85:(-1/11:ℝ)*(x 0) + (-1/11:ℝ)*(x 1) + (-1/11:ℝ)*(x 2) + (-1/11:ℝ)*(x 3) + (-1/11:ℝ)*(x 4) + (-1/11:ℝ)*(x 5) + (-1/11:ℝ)*(x 6) + (-1/11:ℝ)*(x 7) + (-1/11:ℝ)*(x 8) + (-1/11:ℝ)*(x 9) + (-1/11:ℝ)*(x 10) + (g 6)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 6 (by decide) (by simp)
    change g 6≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row87:(-1/11:ℝ)*(x 0) + (-1/11:ℝ)*(x 1) + (-1/11:ℝ)*(x 2) + (-1/11:ℝ)*(x 3) + (-1/11:ℝ)*(x 4) + (-1/11:ℝ)*(x 5) + (-1/11:ℝ)*(x 6) + (-1/11:ℝ)*(x 7) + (-1/11:ℝ)*(x 8) + (-1/11:ℝ)*(x 9) + (-1/11:ℝ)*(x 10) + (g 7)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 7 (by decide) (by simp)
    change g 7≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row89:(-1/11:ℝ)*(x 0) + (-1/11:ℝ)*(x 1) + (-1/11:ℝ)*(x 2) + (-1/11:ℝ)*(x 3) + (-1/11:ℝ)*(x 4) + (-1/11:ℝ)*(x 5) + (-1/11:ℝ)*(x 6) + (-1/11:ℝ)*(x 7) + (-1/11:ℝ)*(x 8) + (-1/11:ℝ)*(x 9) + (-1/11:ℝ)*(x 10) + (g 8)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 8 (by decide) (by simp)
    change g 8≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row91:(-1/11:ℝ)*(x 0) + (-1/11:ℝ)*(x 1) + (-1/11:ℝ)*(x 2) + (-1/11:ℝ)*(x 3) + (-1/11:ℝ)*(x 4) + (-1/11:ℝ)*(x 5) + (-1/11:ℝ)*(x 6) + (-1/11:ℝ)*(x 7) + (-1/11:ℝ)*(x 8) + (-1/11:ℝ)*(x 9) + (-1/11:ℝ)*(x 10) + (g 9)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 9 (by decide) (by simp)
    change g 9≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row93:(-1/11:ℝ)*(x 0) + (-1/11:ℝ)*(x 1) + (-1/11:ℝ)*(x 2) + (-1/11:ℝ)*(x 3) + (-1/11:ℝ)*(x 4) + (-1/11:ℝ)*(x 5) + (-1/11:ℝ)*(x 6) + (-1/11:ℝ)*(x 7) + (-1/11:ℝ)*(x 8) + (-1/11:ℝ)*(x 9) + (-1/11:ℝ)*(x 10) + (g 10)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 10 (by decide) (by simp)
    change g 10≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row95:(-1/11:ℝ)*(x 0) + (-1/11:ℝ)*(x 1) + (-1/11:ℝ)*(x 2) + (-1/11:ℝ)*(x 3) + (-1/11:ℝ)*(x 4) + (-1/11:ℝ)*(x 5) + (-1/11:ℝ)*(x 6) + (-1/11:ℝ)*(x 7) + (-1/11:ℝ)*(x 8) + (-1/11:ℝ)*(x 9) + (-1/11:ℝ)*(x 10) + (g 11)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 11 (by decide) (by simp)
    change g 11≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have cert:=avg_active_11_dual B (F B) (F 0) x y g row0 row1 row5 row7 row12 row14 row17 row20 row24 row27 row31 row36 row38 row43 row45 row50 row52 row56 row57 row64 row66 row70 row71 row76 row78 row80 row81 row82 row83 row85 row87 row89 row91 row93 row95
  have E:=averaged_E_sum M muB 11 (by simp)
  have D:=averaged_D_sum M hF muB bounds 11 (by simp)
  have eFull:subsetAvg (univ:Finset (Fin 11)) 11 (subsetE M)=subsetE M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 11)) (subsetE M)
  have dFull:subsetAvg (univ:Finset (Fin 11)) 11 (subsetD M)=subsetD M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 11)) (subsetD M)
  rw [eFull] at E
  rw [dFull] at D
  change subsetE M univ=∑ j∈range 11,v (j+1) at E
  change subsetD M univ=∑ j∈range 11,g (j+1) at D
  simp only [sum_range_succ,sum_range_zero,zero_add] at E D
  rw [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11] at E
  unfold subsetE base at E
  unfold subsetD at D
  norm_num at E D
  linarith only [E,D,cert]

#print axioms avg_active_11_dual
#print axioms average_exact_active_11_sorted
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

theorem active_11_exact_bound (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)(card:S.card=11)
    (active:∀ i∈S,B≤F (c i)):
    911*M.RB S≤930*M.HB S:=by
  obtain ⟨v,hv,sort⟩:=descending_enumeration c 11 S card
  have vu:(univ:Finset (Fin 11)).map v⊆U:=by rw [hv]; exact hs
  let Q:=restrictRecurrences M v vu
  have vb:∀ i∈(univ:Finset (Fin 11)),((c∘v) i:ℝ)≤B:=by
    intro i hi
    apply bounds (v i);apply hs
    rw [←hv];exact mem_map.mpr ⟨i,hi,rfl⟩
  have va:∀ i:Fin 11, B≤F ((c∘v) i):=by
    intro i;apply active (v i);rw [←hv];exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have H:=average_exact_active_11_sorted Q hF muB vb va sort
  change 911*M.RB (univ.map v)≤930*M.HB (univ.map v) at H
  rwa [hv] at H

theorem active_11_pruned_bound (M:Recurrences F c B U)(hF:StageShape F)
    (B0:0≤B)(bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)
    (card:(activeSet F B c S).card=11):
    911*M.RB S≤930*M.HB S:=by
  rcases le_or_gt B (F 0) with h|h
  · have E:=high_mean_full_eq M hF h bounds S hs
    have H:=B0.trans (hb_ge M hF S hs)
    linarith only [E,H]
  · have R:=rb_eq_prune M hF S hs
    have H:=hb_ge_prune M hF bounds S hs
    have A:=active_11_exact_bound M hF h.le bounds (activeSet F B c S) ((active_subset S).trans hs) card
      (fun i hi=>(active_mem S i).mp hi |>.2)
    linarith only [R,H,A]

theorem actual_integrable_11_active {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x→(c i:ℝ)≤(c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let G:=oneRandomStages F c x
    (activeSet F B c U).card=11 → 911*revealedOrder G≤930*hiddenOrder G:=by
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
  have H:=active_11_pruned_bound Q shape (NNReal.coe_nonneg _) ub U Subset.rfl card
  change 911*revTest G id (insert b (insert x U))≤930*hidSet G (insert b (insert x U)) at H
  have E:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by
    ext i; simp [U];tauto
  rw [E] at H
  change 911*revealedOrder G≤930*hiddenOrder G
  simpa [revTest,hidSet,revealedOrder,hiddenOrder] using H

#print axioms active_11_exact_bound
#print axioms active_11_pruned_bound
#print axioms actual_integrable_11_active


end
end HeterogeneousSure
end OrderValue
