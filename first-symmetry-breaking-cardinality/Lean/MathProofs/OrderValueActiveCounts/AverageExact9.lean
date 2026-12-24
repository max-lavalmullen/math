import MathProofs.OrderValueActiveCounts.AverageActiveRecurrences
import MathProofs.OrderValueActiveCounts.SortedRecurrences
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0

/-- Rational finite-dimensional dual; abstract variables avoid
unfolding the stopping recurrences in the algebraic proof. -/
theorem avg_active_9_dual (B C μ:ℝ)(x y:Fin 9→ℝ)(g:ℕ→ℝ)
    (row0:-1*μ + (x 0) + (y 0)≤0)
    (row3:-1*C + 3*(x 0) + 2*(y 0)≤0)
    (row6:-1*(y 0) + (y 1)≤0)
    (row10:-1*C + 3*(x 1) + 2*(y 1)≤0)
    (row14:-1*μ + (x 2) + (y 2)≤0)
    (row17:-1*C + 3*(x 2) + 2*(y 2)≤0)
    (row20:-1*(y 2) + (y 3)≤0)
    (row24:-1*C + 3*(x 3) + 2*(y 3)≤0)
    (row30:-1*B + 2*(x 4) + (y 4)≤0)
    (row31:-1*C + 3*(x 4) + 2*(y 4)≤0)
    (row36:-1*B + μ + (x 5)≤0)
    (row37:-1*B + 2*(x 5) + (y 5)≤0)
    (row38:-1*C + 3*(x 5) + 2*(y 5)≤0)
    (row43:-1*B + μ + (x 6)≤0)
    (row44:-1*B + 2*(x 6) + (y 6)≤0)
    (row50:-1*B + μ + (x 7)≤0)
    (row51:-1*B + 2*(x 7) + (y 7)≤0)
    (row57:-1*B + μ + (x 8)≤0)
    (row59:-1*C + 3*(x 8) + 2*(y 8)≤0)
    (row62:(-1/9:ℝ)*(y 0) + (-1/9:ℝ)*(y 1) + (-1/9:ℝ)*(y 2) + (-1/9:ℝ)*(y 3) + (-1/9:ℝ)*(y 4) + (-1/9:ℝ)*(y 5) + (-1/9:ℝ)*(y 6) + (-1/9:ℝ)*(y 7) + (-1/9:ℝ)*(y 8) + (g 1)≤0)
    (row64:(-1/3:ℝ)*(y 0) + (-11/36:ℝ)*(y 1) + (-5/18:ℝ)*(y 2) + (-1/4:ℝ)*(y 3) + (-2/9:ℝ)*(y 4) + (-7/36:ℝ)*(y 5) + (-1/6:ℝ)*(y 6) + (-5/36:ℝ)*(y 7) + (-1/9:ℝ)*(y 8) + (g 2)≤0)
    (row65:(-1/9:ℝ)*(x 0) + (-1/9:ℝ)*(x 1) + (-1/9:ℝ)*(x 2) + (-1/9:ℝ)*(x 3) + (-1/9:ℝ)*(x 4) + (-1/9:ℝ)*(x 5) + (-1/9:ℝ)*(x 6) + (-1/9:ℝ)*(x 7) + (-1/9:ℝ)*(x 8) + (g 3)≤0)
    (row66:(-2/3:ℝ)*(y 0) + (-5/9:ℝ)*(y 1) + (-115/252:ℝ)*(y 2) + (-31/84:ℝ)*(y 3) + (-37/126:ℝ)*(y 4) + (-29/126:ℝ)*(y 5) + (-5/28:ℝ)*(y 6) + (-5/36:ℝ)*(y 7) + (-1/9:ℝ)*(y 8) + (g 3)≤0)
    (row67:(-1/9:ℝ)*(x 0) + (-1/9:ℝ)*(x 1) + (-1/9:ℝ)*(x 2) + (-1/9:ℝ)*(x 3) + (-1/9:ℝ)*(x 4) + (-1/9:ℝ)*(x 5) + (-1/9:ℝ)*(x 6) + (-1/9:ℝ)*(x 7) + (-1/9:ℝ)*(x 8) + (g 4)≤0)
    (row69:(-1/9:ℝ)*(x 0) + (-1/9:ℝ)*(x 1) + (-1/9:ℝ)*(x 2) + (-1/9:ℝ)*(x 3) + (-1/9:ℝ)*(x 4) + (-1/9:ℝ)*(x 5) + (-1/9:ℝ)*(x 6) + (-1/9:ℝ)*(x 7) + (-1/9:ℝ)*(x 8) + (g 5)≤0)
    (row71:(-1/9:ℝ)*(x 0) + (-1/9:ℝ)*(x 1) + (-1/9:ℝ)*(x 2) + (-1/9:ℝ)*(x 3) + (-1/9:ℝ)*(x 4) + (-1/9:ℝ)*(x 5) + (-1/9:ℝ)*(x 6) + (-1/9:ℝ)*(x 7) + (-1/9:ℝ)*(x 8) + (g 6)≤0)
    (row73:(-1/9:ℝ)*(x 0) + (-1/9:ℝ)*(x 1) + (-1/9:ℝ)*(x 2) + (-1/9:ℝ)*(x 3) + (-1/9:ℝ)*(x 4) + (-1/9:ℝ)*(x 5) + (-1/9:ℝ)*(x 6) + (-1/9:ℝ)*(x 7) + (-1/9:ℝ)*(x 8) + (g 7)≤0)
    (row75:(-1/9:ℝ)*(x 0) + (-1/9:ℝ)*(x 1) + (-1/9:ℝ)*(x 2) + (-1/9:ℝ)*(x 3) + (-1/9:ℝ)*(x 4) + (-1/9:ℝ)*(x 5) + (-1/9:ℝ)*(x 6) + (-1/9:ℝ)*(x 7) + (-1/9:ℝ)*(x 8) + (g 8)≤0)
    (row77:(-1/9:ℝ)*(x 0) + (-1/9:ℝ)*(x 1) + (-1/9:ℝ)*(x 2) + (-1/9:ℝ)*(x 3) + (-1/9:ℝ)*(x 4) + (-1/9:ℝ)*(x 5) + (-1/9:ℝ)*(x 6) + (-1/9:ℝ)*(x 7) + (-1/9:ℝ)*(x 8) + (g 9)≤0)
    : (-4/345:ℝ)*B + (-4/345:ℝ)*C + (-4/1035:ℝ)*(y 0) + (-2/1035:ℝ)*(y 1) + (-2/1725:ℝ)*(y 2) + (-4/5175:ℝ)*(y 3) + (-4/7245:ℝ)*(y 4) + (-1/2415:ℝ)*(y 5) + (-1/3105:ℝ)*(y 6) + (-4/15525:ℝ)*(y 7) + (-4/18975:ℝ)*(y 8) + (1/110:ℝ)*(g 1) + (1/110:ℝ)*(g 2) + (1/110:ℝ)*(g 3) + (1/110:ℝ)*(g 4) + (1/110:ℝ)*(g 5) + (1/110:ℝ)*(g 6) + (1/110:ℝ)*(g 7) + (1/110:ℝ)*(g 8) + (1/110:ℝ)*(g 9)≤0:=by
    linear_combination (301/273240:ℝ)*row0 + (1459/819720:ℝ)*row3 + (581/819720:ℝ)*row6 + (4/1863:ℝ)*row10 + (5587/1912680:ℝ)*row14 + (6733/5738040:ℝ)*row17 + (4397/14345100:ℝ)*row20 + (4/1863:ℝ)*row24 + (19/41580:ℝ)*row30 + (881/478170:ℝ)*row31 + (89/227700:ℝ)*row36 + (10499/9563400:ℝ)*row37 + (512/398475:ℝ)*row38 + (1/86940:ℝ)*row43 + (559/173880:ℝ)*row44 + (13/15525:ℝ)*row50 + (29/10350:ℝ)*row51 + (1901/683100:ℝ)*row57 + (833/683100:ℝ)*row59 + (1/110:ℝ)*row62 + (1/110:ℝ)*row64 + (13/3795:ℝ)*row65 + (43/7590:ℝ)*row66 + (1/110:ℝ)*row67 + (1/110:ℝ)*row69 + (1/110:ℝ)*row71 + (1/110:ℝ)*row73 + (1/110:ℝ)*row75 + (1/110:ℝ)*row77

/-- Same sharp bound from subset-cardinality averages. -/
theorem average_exact_active_9_sorted {F:ℝ→ℝ}{c:Fin 9→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 9)),(c i:ℝ)≤B)
    (act:∀ i:Fin 9, B≤F (c i))(sorted:Antitone c):
    337*M.RB univ≤345*M.HB univ:=by
  let x:Fin 9→ℝ:=fun i=>deficit F B (c i)
  let y:Fin 9→ℝ:=fun i=>surplus F B (c i)
  let g:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetG M)
  let v:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetV M)
  have v0:v 0=0:=by
    simp [v,subsetAvg_zero,subsetV_empty M muB]
  have enum:(univ:Finset (Fin 9))=({0,1,2,3,4,5,6,7,8}:Finset (Fin 9)):=by decide
  have w1:subsetAvg (univ:Finset (Fin 9)) 1 (fun T=>F (top c T)-B)=(1/9:ℝ)*(y 0) + (1/9:ℝ)*(y 1) + (1/9:ℝ)*(y 2) + (1/9:ℝ)*(y 3) + (1/9:ℝ)*(y 4) + (1/9:ℝ)*(y 5) + (1/9:ℝ)*(y 6) + (1/9:ℝ)*(y 7) + (1/9:ℝ)*(y 8):=by
    rw [averaged_rank_max c sorted F B 0]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 9)∉({1,2,3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (1:Fin 9)∉({2,3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (2:Fin 9)∉({3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (3:Fin 9)∉({4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (4:Fin 9)∉({5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (5:Fin 9)∉({6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (6:Fin 9)∉({7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (7:Fin 9)∉({8}:Finset (Fin 9))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v1:v 1=(1/9:ℝ)*(y 0) + (1/9:ℝ)*(y 1) + (1/9:ℝ)*(y 2) + (1/9:ℝ)*(y 3) + (1/9:ℝ)*(y 4) + (1/9:ℝ)*(y 5) + (1/9:ℝ)*(y 6) + (1/9:ℝ)*(y 7) + (1/9:ℝ)*(y 8):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 0 (by simp)
    change v 1=subsetAvg univ 1 (fun T=>F (top c T)-B)+v 0 at H
    linarith only [H,w1,v0]
  have w2:subsetAvg (univ:Finset (Fin 9)) 2 (fun T=>F (top c T)-B)=(2/9:ℝ)*(y 0) + (7/36:ℝ)*(y 1) + (1/6:ℝ)*(y 2) + (5/36:ℝ)*(y 3) + (1/9:ℝ)*(y 4) + (1/12:ℝ)*(y 5) + (1/18:ℝ)*(y 6) + (1/36:ℝ)*(y 7):=by
    rw [averaged_rank_max c sorted F B 1]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 9)∉({1,2,3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (1:Fin 9)∉({2,3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (2:Fin 9)∉({3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (3:Fin 9)∉({4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (4:Fin 9)∉({5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (5:Fin 9)∉({6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (6:Fin 9)∉({7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (7:Fin 9)∉({8}:Finset (Fin 9))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v2:v 2=(1/3:ℝ)*(y 0) + (11/36:ℝ)*(y 1) + (5/18:ℝ)*(y 2) + (1/4:ℝ)*(y 3) + (2/9:ℝ)*(y 4) + (7/36:ℝ)*(y 5) + (1/6:ℝ)*(y 6) + (5/36:ℝ)*(y 7) + (1/9:ℝ)*(y 8):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 1 (by simp)
    change v 2=subsetAvg univ 2 (fun T=>F (top c T)-B)+v 1 at H
    linarith only [H,w2,v1]
  have w3:subsetAvg (univ:Finset (Fin 9)) 3 (fun T=>F (top c T)-B)=(1/3:ℝ)*(y 0) + (1/4:ℝ)*(y 1) + (5/28:ℝ)*(y 2) + (5/42:ℝ)*(y 3) + (1/14:ℝ)*(y 4) + (1/28:ℝ)*(y 5) + (1/84:ℝ)*(y 6):=by
    rw [averaged_rank_max c sorted F B 2]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 9)∉({1,2,3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (1:Fin 9)∉({2,3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (2:Fin 9)∉({3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (3:Fin 9)∉({4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (4:Fin 9)∉({5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (5:Fin 9)∉({6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (6:Fin 9)∉({7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (7:Fin 9)∉({8}:Finset (Fin 9))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v3:v 3=(2/3:ℝ)*(y 0) + (5/9:ℝ)*(y 1) + (115/252:ℝ)*(y 2) + (31/84:ℝ)*(y 3) + (37/126:ℝ)*(y 4) + (29/126:ℝ)*(y 5) + (5/28:ℝ)*(y 6) + (5/36:ℝ)*(y 7) + (1/9:ℝ)*(y 8):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 2 (by simp)
    change v 3=subsetAvg univ 3 (fun T=>F (top c T)-B)+v 2 at H
    linarith only [H,w3,v2]
  have w4:subsetAvg (univ:Finset (Fin 9)) 4 (fun T=>F (top c T)-B)=(4/9:ℝ)*(y 0) + (5/18:ℝ)*(y 1) + (10/63:ℝ)*(y 2) + (5/63:ℝ)*(y 3) + (2/63:ℝ)*(y 4) + (1/126:ℝ)*(y 5):=by
    rw [averaged_rank_max c sorted F B 3]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 9)∉({1,2,3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (1:Fin 9)∉({2,3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (2:Fin 9)∉({3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (3:Fin 9)∉({4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (4:Fin 9)∉({5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (5:Fin 9)∉({6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (6:Fin 9)∉({7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (7:Fin 9)∉({8}:Finset (Fin 9))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v4:v 4=(10/9:ℝ)*(y 0) + (5/6:ℝ)*(y 1) + (155/252:ℝ)*(y 2) + (113/252:ℝ)*(y 3) + (41/126:ℝ)*(y 4) + (5/21:ℝ)*(y 5) + (5/28:ℝ)*(y 6) + (5/36:ℝ)*(y 7) + (1/9:ℝ)*(y 8):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 3 (by simp)
    change v 4=subsetAvg univ 4 (fun T=>F (top c T)-B)+v 3 at H
    linarith only [H,w4,v3]
  have w5:subsetAvg (univ:Finset (Fin 9)) 5 (fun T=>F (top c T)-B)=(5/9:ℝ)*(y 0) + (5/18:ℝ)*(y 1) + (5/42:ℝ)*(y 2) + (5/126:ℝ)*(y 3) + (1/126:ℝ)*(y 4):=by
    rw [averaged_rank_max c sorted F B 4]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 9)∉({1,2,3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (1:Fin 9)∉({2,3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (2:Fin 9)∉({3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (3:Fin 9)∉({4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (4:Fin 9)∉({5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (5:Fin 9)∉({6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (6:Fin 9)∉({7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (7:Fin 9)∉({8}:Finset (Fin 9))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v5:v 5=(5/3:ℝ)*(y 0) + (10/9:ℝ)*(y 1) + (185/252:ℝ)*(y 2) + (41/84:ℝ)*(y 3) + (1/3:ℝ)*(y 4) + (5/21:ℝ)*(y 5) + (5/28:ℝ)*(y 6) + (5/36:ℝ)*(y 7) + (1/9:ℝ)*(y 8):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 4 (by simp)
    change v 5=subsetAvg univ 5 (fun T=>F (top c T)-B)+v 4 at H
    linarith only [H,w5,v4]
  have w6:subsetAvg (univ:Finset (Fin 9)) 6 (fun T=>F (top c T)-B)=(2/3:ℝ)*(y 0) + (1/4:ℝ)*(y 1) + (1/14:ℝ)*(y 2) + (1/84:ℝ)*(y 3):=by
    rw [averaged_rank_max c sorted F B 5]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 9)∉({1,2,3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (1:Fin 9)∉({2,3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (2:Fin 9)∉({3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (3:Fin 9)∉({4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (4:Fin 9)∉({5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (5:Fin 9)∉({6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (6:Fin 9)∉({7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (7:Fin 9)∉({8}:Finset (Fin 9))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v6:v 6=(7/3:ℝ)*(y 0) + (49/36:ℝ)*(y 1) + (29/36:ℝ)*(y 2) + (1/2:ℝ)*(y 3) + (1/3:ℝ)*(y 4) + (5/21:ℝ)*(y 5) + (5/28:ℝ)*(y 6) + (5/36:ℝ)*(y 7) + (1/9:ℝ)*(y 8):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 5 (by simp)
    change v 6=subsetAvg univ 6 (fun T=>F (top c T)-B)+v 5 at H
    linarith only [H,w6,v5]
  have w7:subsetAvg (univ:Finset (Fin 9)) 7 (fun T=>F (top c T)-B)=(7/9:ℝ)*(y 0) + (7/36:ℝ)*(y 1) + (1/36:ℝ)*(y 2):=by
    rw [averaged_rank_max c sorted F B 6]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 9)∉({1,2,3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (1:Fin 9)∉({2,3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (2:Fin 9)∉({3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (3:Fin 9)∉({4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (4:Fin 9)∉({5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (5:Fin 9)∉({6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (6:Fin 9)∉({7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (7:Fin 9)∉({8}:Finset (Fin 9))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v7:v 7=(28/9:ℝ)*(y 0) + (14/9:ℝ)*(y 1) + (5/6:ℝ)*(y 2) + (1/2:ℝ)*(y 3) + (1/3:ℝ)*(y 4) + (5/21:ℝ)*(y 5) + (5/28:ℝ)*(y 6) + (5/36:ℝ)*(y 7) + (1/9:ℝ)*(y 8):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 6 (by simp)
    change v 7=subsetAvg univ 7 (fun T=>F (top c T)-B)+v 6 at H
    linarith only [H,w7,v6]
  have w8:subsetAvg (univ:Finset (Fin 9)) 8 (fun T=>F (top c T)-B)=(8/9:ℝ)*(y 0) + (1/9:ℝ)*(y 1):=by
    rw [averaged_rank_max c sorted F B 7]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 9)∉({1,2,3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (1:Fin 9)∉({2,3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (2:Fin 9)∉({3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (3:Fin 9)∉({4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (4:Fin 9)∉({5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (5:Fin 9)∉({6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (6:Fin 9)∉({7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (7:Fin 9)∉({8}:Finset (Fin 9))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v8:v 8=4*(y 0) + (5/3:ℝ)*(y 1) + (5/6:ℝ)*(y 2) + (1/2:ℝ)*(y 3) + (1/3:ℝ)*(y 4) + (5/21:ℝ)*(y 5) + (5/28:ℝ)*(y 6) + (5/36:ℝ)*(y 7) + (1/9:ℝ)*(y 8):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 7 (by simp)
    change v 8=subsetAvg univ 8 (fun T=>F (top c T)-B)+v 7 at H
    linarith only [H,w8,v7]
  have w9:subsetAvg (univ:Finset (Fin 9)) 9 (fun T=>F (top c T)-B)=(y 0):=by
    rw [averaged_rank_max c sorted F B 8]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 9)∉({1,2,3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (1:Fin 9)∉({2,3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (2:Fin 9)∉({3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (3:Fin 9)∉({4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (4:Fin 9)∉({5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (5:Fin 9)∉({6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (6:Fin 9)∉({7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (7:Fin 9)∉({8}:Finset (Fin 9))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v9:v 9=5*(y 0) + (5/3:ℝ)*(y 1) + (5/6:ℝ)*(y 2) + (1/2:ℝ)*(y 3) + (1/3:ℝ)*(y 4) + (5/21:ℝ)*(y 5) + (5/28:ℝ)*(y 6) + (5/36:ℝ)*(y 7) + (1/9:ℝ)*(y 8):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 8 (by simp)
    change v 9=subsetAvg univ 9 (fun T=>F (top c T)-B)+v 8 at H
    linarith only [H,w9,v8]
  have row0:-1*(F 0) + (x 0) + (y 0)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 0))]
  have row3:-1*(F B) + 3*(x 0) + 2*(y 0)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 0)) (bounds 0 (mem_univ _)) muB (act 0)).2.2.2]
  have row6:-1*(y 0) + (y 1)≤0:=by
    have Q:(c 1:ℝ)≤c 0:=by exact_mod_cast sorted (by decide : (0:Fin 9)≤1)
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
  have row20:-1*(y 2) + (y 3)≤0:=by
    have Q:(c 3:ℝ)≤c 2:=by exact_mod_cast sorted (by decide : (2:Fin 9)≤3)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row24:-1*(F B) + 3*(x 3) + 2*(y 3)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 3)) (bounds 3 (mem_univ _)) muB (act 3)).2.2.2]
  have row30:-1*B + 2*(x 4) + (y 4)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 4)) (bounds 4 (mem_univ _)) muB (act 4)).2.2.1]
  have row31:-1*(F B) + 3*(x 4) + 2*(y 4)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 4)) (bounds 4 (mem_univ _)) muB (act 4)).2.2.2]
  have row36:-1*B + (F 0) + (x 5)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 5:ℝ)]
  have row37:-1*B + 2*(x 5) + (y 5)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 5)) (bounds 5 (mem_univ _)) muB (act 5)).2.2.1]
  have row38:-1*(F B) + 3*(x 5) + 2*(y 5)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 5)) (bounds 5 (mem_univ _)) muB (act 5)).2.2.2]
  have row43:-1*B + (F 0) + (x 6)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 6:ℝ)]
  have row44:-1*B + 2*(x 6) + (y 6)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 6)) (bounds 6 (mem_univ _)) muB (act 6)).2.2.1]
  have row50:-1*B + (F 0) + (x 7)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 7:ℝ)]
  have row51:-1*B + 2*(x 7) + (y 7)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 7)) (bounds 7 (mem_univ _)) muB (act 7)).2.2.1]
  have row57:-1*B + (F 0) + (x 8)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 8:ℝ)]
  have row59:-1*(F B) + 3*(x 8) + 2*(y 8)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 8)) (bounds 8 (mem_univ _)) muB (act 8)).2.2.2]
  have avgX:xAvg F B c univ=(1/9:ℝ)*(x 0) + (1/9:ℝ)*(x 1) + (1/9:ℝ)*(x 2) + (1/9:ℝ)*(x 3) + (1/9:ℝ)*(x 4) + (1/9:ℝ)*(x 5) + (1/9:ℝ)*(x 6) + (1/9:ℝ)*(x 7) + (1/9:ℝ)*(x 8):=by
    unfold xAvg average
    simp only [card_univ,Fintype.card_fin]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 9)∉({1,2,3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (1:Fin 9)∉({2,3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (2:Fin 9)∉({3,4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (3:Fin 9)∉({4,5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (4:Fin 9)∉({5,6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (5:Fin 9)∉({6,7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (6:Fin 9)∉({7,8}:Finset (Fin 9))),Finset.sum_insert (by decide : (7:Fin 9)∉({8}:Finset (Fin 9))),Finset.sum_singleton]
    norm_num [x] <;> ring
  have row62:(-1/9:ℝ)*(y 0) + (-1/9:ℝ)*(y 1) + (-1/9:ℝ)*(y 2) + (-1/9:ℝ)*(y 3) + (-1/9:ℝ)*(y 4) + (-1/9:ℝ)*(y 5) + (-1/9:ℝ)*(y 6) + (-1/9:ℝ)*(y 7) + (-1/9:ℝ)*(y 8) + (g 1)≤0:=by
    have A:=averaged_G_le_V M 1
    change g 1≤v 1 at A
    rw [v1] at A
    linarith only [A]
  have row64:(-1/3:ℝ)*(y 0) + (-11/36:ℝ)*(y 1) + (-5/18:ℝ)*(y 2) + (-1/4:ℝ)*(y 3) + (-2/9:ℝ)*(y 4) + (-7/36:ℝ)*(y 5) + (-1/6:ℝ)*(y 6) + (-5/36:ℝ)*(y 7) + (-1/9:ℝ)*(y 8) + (g 2)≤0:=by
    have A:=averaged_G_le_V M 2
    change g 2≤v 2 at A
    rw [v2] at A
    linarith only [A]
  have row65:(-1/9:ℝ)*(x 0) + (-1/9:ℝ)*(x 1) + (-1/9:ℝ)*(x 2) + (-1/9:ℝ)*(x 3) + (-1/9:ℝ)*(x 4) + (-1/9:ℝ)*(x 5) + (-1/9:ℝ)*(x 6) + (-1/9:ℝ)*(x 7) + (-1/9:ℝ)*(x 8) + (g 3)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 3 (by decide) (by simp)
    change g 3≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row66:(-2/3:ℝ)*(y 0) + (-5/9:ℝ)*(y 1) + (-115/252:ℝ)*(y 2) + (-31/84:ℝ)*(y 3) + (-37/126:ℝ)*(y 4) + (-29/126:ℝ)*(y 5) + (-5/28:ℝ)*(y 6) + (-5/36:ℝ)*(y 7) + (-1/9:ℝ)*(y 8) + (g 3)≤0:=by
    have A:=averaged_G_le_V M 3
    change g 3≤v 3 at A
    rw [v3] at A
    linarith only [A]
  have row67:(-1/9:ℝ)*(x 0) + (-1/9:ℝ)*(x 1) + (-1/9:ℝ)*(x 2) + (-1/9:ℝ)*(x 3) + (-1/9:ℝ)*(x 4) + (-1/9:ℝ)*(x 5) + (-1/9:ℝ)*(x 6) + (-1/9:ℝ)*(x 7) + (-1/9:ℝ)*(x 8) + (g 4)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 4 (by decide) (by simp)
    change g 4≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row69:(-1/9:ℝ)*(x 0) + (-1/9:ℝ)*(x 1) + (-1/9:ℝ)*(x 2) + (-1/9:ℝ)*(x 3) + (-1/9:ℝ)*(x 4) + (-1/9:ℝ)*(x 5) + (-1/9:ℝ)*(x 6) + (-1/9:ℝ)*(x 7) + (-1/9:ℝ)*(x 8) + (g 5)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 5 (by decide) (by simp)
    change g 5≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row71:(-1/9:ℝ)*(x 0) + (-1/9:ℝ)*(x 1) + (-1/9:ℝ)*(x 2) + (-1/9:ℝ)*(x 3) + (-1/9:ℝ)*(x 4) + (-1/9:ℝ)*(x 5) + (-1/9:ℝ)*(x 6) + (-1/9:ℝ)*(x 7) + (-1/9:ℝ)*(x 8) + (g 6)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 6 (by decide) (by simp)
    change g 6≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row73:(-1/9:ℝ)*(x 0) + (-1/9:ℝ)*(x 1) + (-1/9:ℝ)*(x 2) + (-1/9:ℝ)*(x 3) + (-1/9:ℝ)*(x 4) + (-1/9:ℝ)*(x 5) + (-1/9:ℝ)*(x 6) + (-1/9:ℝ)*(x 7) + (-1/9:ℝ)*(x 8) + (g 7)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 7 (by decide) (by simp)
    change g 7≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row75:(-1/9:ℝ)*(x 0) + (-1/9:ℝ)*(x 1) + (-1/9:ℝ)*(x 2) + (-1/9:ℝ)*(x 3) + (-1/9:ℝ)*(x 4) + (-1/9:ℝ)*(x 5) + (-1/9:ℝ)*(x 6) + (-1/9:ℝ)*(x 7) + (-1/9:ℝ)*(x 8) + (g 8)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 8 (by decide) (by simp)
    change g 8≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row77:(-1/9:ℝ)*(x 0) + (-1/9:ℝ)*(x 1) + (-1/9:ℝ)*(x 2) + (-1/9:ℝ)*(x 3) + (-1/9:ℝ)*(x 4) + (-1/9:ℝ)*(x 5) + (-1/9:ℝ)*(x 6) + (-1/9:ℝ)*(x 7) + (-1/9:ℝ)*(x 8) + (g 9)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 9 (by decide) (by simp)
    change g 9≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have cert:=avg_active_9_dual B (F B) (F 0) x y g row0 row3 row6 row10 row14 row17 row20 row24 row30 row31 row36 row37 row38 row43 row44 row50 row51 row57 row59 row62 row64 row65 row66 row67 row69 row71 row73 row75 row77
  have E:=averaged_E_sum M muB 9 (by simp)
  have D:=averaged_D_sum M hF muB bounds 9 (by simp)
  have eFull:subsetAvg (univ:Finset (Fin 9)) 9 (subsetE M)=subsetE M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 9)) (subsetE M)
  have dFull:subsetAvg (univ:Finset (Fin 9)) 9 (subsetD M)=subsetD M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 9)) (subsetD M)
  rw [eFull] at E
  rw [dFull] at D
  change subsetE M univ=∑ j∈range 9,v (j+1) at E
  change subsetD M univ=∑ j∈range 9,g (j+1) at D
  simp only [sum_range_succ,sum_range_zero,zero_add] at E D
  rw [v1,v2,v3,v4,v5,v6,v7,v8,v9] at E
  unfold subsetE base at E
  unfold subsetD at D
  norm_num at E D
  linarith only [E,D,cert]

#print axioms avg_active_9_dual
#print axioms average_exact_active_9_sorted
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

theorem active_9_exact_bound (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)(card:S.card=9)
    (active:∀ i∈S,B≤F (c i)):
    337*M.RB S≤345*M.HB S:=by
  obtain ⟨v,hv,sort⟩:=descending_enumeration c 9 S card
  have vu:(univ:Finset (Fin 9)).map v⊆U:=by rw [hv]; exact hs
  let Q:=restrictRecurrences M v vu
  have vb:∀ i∈(univ:Finset (Fin 9)),((c∘v) i:ℝ)≤B:=by
    intro i hi
    apply bounds (v i);apply hs
    rw [←hv];exact mem_map.mpr ⟨i,hi,rfl⟩
  have va:∀ i:Fin 9, B≤F ((c∘v) i):=by
    intro i;apply active (v i);rw [←hv];exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have H:=average_exact_active_9_sorted Q hF muB vb va sort
  change 337*M.RB (univ.map v)≤345*M.HB (univ.map v) at H
  rwa [hv] at H

theorem active_9_pruned_bound (M:Recurrences F c B U)(hF:StageShape F)
    (B0:0≤B)(bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)
    (card:(activeSet F B c S).card=9):
    337*M.RB S≤345*M.HB S:=by
  rcases le_or_gt B (F 0) with h|h
  · have E:=high_mean_full_eq M hF h bounds S hs
    have H:=B0.trans (hb_ge M hF S hs)
    linarith only [E,H]
  · have R:=rb_eq_prune M hF S hs
    have H:=hb_ge_prune M hF bounds S hs
    have A:=active_9_exact_bound M hF h.le bounds (activeSet F B c S) ((active_subset S).trans hs) card
      (fun i hi=>(active_mem S i).mp hi |>.2)
    linarith only [R,H,A]

theorem actual_integrable_9_active {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x→(c i:ℝ)≤(c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let G:=oneRandomStages F c x
    (activeSet F B c U).card=9 → 337*revealedOrder G≤345*hiddenOrder G:=by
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
  have H:=active_9_pruned_bound Q shape (NNReal.coe_nonneg _) ub U Subset.rfl card
  change 337*revTest G id (insert b (insert x U))≤345*hidSet G (insert b (insert x U)) at H
  have E:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by
    ext i; simp [U];tauto
  rw [E] at H
  change 337*revealedOrder G≤345*hiddenOrder G
  simpa [revTest,hidSet,revealedOrder,hiddenOrder] using H

#print axioms active_9_exact_bound
#print axioms active_9_pruned_bound
#print axioms actual_integrable_9_active


end
end HeterogeneousSure
end OrderValue
