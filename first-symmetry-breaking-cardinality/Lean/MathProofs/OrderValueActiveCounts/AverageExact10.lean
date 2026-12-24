import MathProofs.OrderValueActiveCounts.AverageActiveRecurrences
import MathProofs.OrderValueActiveCounts.SortedRecurrences
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0

/-- Rational finite-dimensional dual; abstract variables avoid
unfolding the stopping recurrences in the algebraic proof. -/
theorem avg_active_10_dual (B C μ:ℝ)(x y:Fin 10→ℝ)(g:ℕ→ℝ)
    (row0:-1*μ + (x 0) + (y 0)≤0)
    (row1:-1*B + μ + (x 0)≤0)
    (row6:-1*(y 0) + (y 1)≤0)
    (row10:-1*C + 3*(x 1) + 2*(y 1)≤0)
    (row13:-1*(y 1) + (y 2)≤0)
    (row17:-1*C + 3*(x 2) + 2*(y 2)≤0)
    (row20:-1*(y 2) + (y 3)≤0)
    (row24:-1*C + 3*(x 3) + 2*(y 3)≤0)
    (row27:-1*(y 3) + (y 4)≤0)
    (row31:-1*C + 3*(x 4) + 2*(y 4)≤0)
    (row38:-1*C + 3*(x 5) + 2*(y 5)≤0)
    (row41:-1*(y 5) + (y 6)≤0)
    (row45:-1*C + 3*(x 6) + 2*(y 6)≤0)
    (row48:-1*(y 6) + (y 7)≤0)
    (row49:-1*μ + (x 7) + (y 7)≤0)
    (row50:-1*B + μ + (x 7)≤0)
    (row57:-1*B + μ + (x 8)≤0)
    (row58:-1*B + 2*(x 8) + (y 8)≤0)
    (row63:-1*μ + (x 9) + (y 9)≤0)
    (row64:-1*B + μ + (x 9)≤0)
    (row69:(-1/10:ℝ)*(y 0) + (-1/10:ℝ)*(y 1) + (-1/10:ℝ)*(y 2) + (-1/10:ℝ)*(y 3) + (-1/10:ℝ)*(y 4) + (-1/10:ℝ)*(y 5) + (-1/10:ℝ)*(y 6) + (-1/10:ℝ)*(y 7) + (-1/10:ℝ)*(y 8) + (-1/10:ℝ)*(y 9) + (g 1)≤0)
    (row71:(-3/10:ℝ)*(y 0) + (-5/18:ℝ)*(y 1) + (-23/90:ℝ)*(y 2) + (-7/30:ℝ)*(y 3) + (-19/90:ℝ)*(y 4) + (-17/90:ℝ)*(y 5) + (-1/6:ℝ)*(y 6) + (-13/90:ℝ)*(y 7) + (-11/90:ℝ)*(y 8) + (-1/10:ℝ)*(y 9) + (g 2)≤0)
    (row72:(-1/10:ℝ)*(x 0) + (-1/10:ℝ)*(x 1) + (-1/10:ℝ)*(x 2) + (-1/10:ℝ)*(x 3) + (-1/10:ℝ)*(x 4) + (-1/10:ℝ)*(x 5) + (-1/10:ℝ)*(x 6) + (-1/10:ℝ)*(x 7) + (-1/10:ℝ)*(x 8) + (-1/10:ℝ)*(x 9) + (g 3)≤0)
    (row73:(-3/5:ℝ)*(y 0) + (-23/45:ℝ)*(y 1) + (-31/72:ℝ)*(y 2) + (-43/120:ℝ)*(y 3) + (-53/180:ℝ)*(y 4) + (-43/180:ℝ)*(y 5) + (-23/120:ℝ)*(y 6) + (-11/72:ℝ)*(y 7) + (-11/90:ℝ)*(y 8) + (-1/10:ℝ)*(y 9) + (g 3)≤0)
    (row74:(-1/10:ℝ)*(x 0) + (-1/10:ℝ)*(x 1) + (-1/10:ℝ)*(x 2) + (-1/10:ℝ)*(x 3) + (-1/10:ℝ)*(x 4) + (-1/10:ℝ)*(x 5) + (-1/10:ℝ)*(x 6) + (-1/10:ℝ)*(x 7) + (-1/10:ℝ)*(x 8) + (-1/10:ℝ)*(x 9) + (g 4)≤0)
    (row76:(-1/10:ℝ)*(x 0) + (-1/10:ℝ)*(x 1) + (-1/10:ℝ)*(x 2) + (-1/10:ℝ)*(x 3) + (-1/10:ℝ)*(x 4) + (-1/10:ℝ)*(x 5) + (-1/10:ℝ)*(x 6) + (-1/10:ℝ)*(x 7) + (-1/10:ℝ)*(x 8) + (-1/10:ℝ)*(x 9) + (g 5)≤0)
    (row78:(-1/10:ℝ)*(x 0) + (-1/10:ℝ)*(x 1) + (-1/10:ℝ)*(x 2) + (-1/10:ℝ)*(x 3) + (-1/10:ℝ)*(x 4) + (-1/10:ℝ)*(x 5) + (-1/10:ℝ)*(x 6) + (-1/10:ℝ)*(x 7) + (-1/10:ℝ)*(x 8) + (-1/10:ℝ)*(x 9) + (g 6)≤0)
    (row80:(-1/10:ℝ)*(x 0) + (-1/10:ℝ)*(x 1) + (-1/10:ℝ)*(x 2) + (-1/10:ℝ)*(x 3) + (-1/10:ℝ)*(x 4) + (-1/10:ℝ)*(x 5) + (-1/10:ℝ)*(x 6) + (-1/10:ℝ)*(x 7) + (-1/10:ℝ)*(x 8) + (-1/10:ℝ)*(x 9) + (g 7)≤0)
    (row82:(-1/10:ℝ)*(x 0) + (-1/10:ℝ)*(x 1) + (-1/10:ℝ)*(x 2) + (-1/10:ℝ)*(x 3) + (-1/10:ℝ)*(x 4) + (-1/10:ℝ)*(x 5) + (-1/10:ℝ)*(x 6) + (-1/10:ℝ)*(x 7) + (-1/10:ℝ)*(x 8) + (-1/10:ℝ)*(x 9) + (g 8)≤0)
    (row84:(-1/10:ℝ)*(x 0) + (-1/10:ℝ)*(x 1) + (-1/10:ℝ)*(x 2) + (-1/10:ℝ)*(x 3) + (-1/10:ℝ)*(x 4) + (-1/10:ℝ)*(x 5) + (-1/10:ℝ)*(x 6) + (-1/10:ℝ)*(x 7) + (-1/10:ℝ)*(x 8) + (-1/10:ℝ)*(x 9) + (g 9)≤0)
    (row86:(-1/10:ℝ)*(x 0) + (-1/10:ℝ)*(x 1) + (-1/10:ℝ)*(x 2) + (-1/10:ℝ)*(x 3) + (-1/10:ℝ)*(x 4) + (-1/10:ℝ)*(x 5) + (-1/10:ℝ)*(x 6) + (-1/10:ℝ)*(x 7) + (-1/10:ℝ)*(x 8) + (-1/10:ℝ)*(x 9) + (g 10)≤0)
    : (-27/2486:ℝ)*B + (-27/2486:ℝ)*C + (-9/2486:ℝ)*(y 0) + (-9/4972:ℝ)*(y 1) + (-27/24860:ℝ)*(y 2) + (-9/12430:ℝ)*(y 3) + (-9/17402:ℝ)*(y 4) + (-27/69608:ℝ)*(y 5) + (-3/9944:ℝ)*(y 6) + (-3/12430:ℝ)*(y 7) + (-27/136730:ℝ)*(y 8) + (-9/54692:ℝ)*(y 9) + (1/132:ℝ)*(g 1) + (1/132:ℝ)*(g 2) + (1/132:ℝ)*(g 3) + (1/132:ℝ)*(g 4) + (1/132:ℝ)*(g 5) + (1/132:ℝ)*(g 6) + (1/132:ℝ)*(g 7) + (1/132:ℝ)*(g 8) + (1/132:ℝ)*(g 9) + (1/132:ℝ)*(g 10)≤0:=by
    linear_combination (3169/626472:ℝ)*row0 + (233/626472:ℝ)*row1 + (5849/3132360:ℝ)*row6 + (9/4972:ℝ)*row10 + (761/626472:ℝ)*row13 + (9/4972:ℝ)*row17 + (3221/6264720:ℝ)*row20 + (9/4972:ℝ)*row24 + (47/626472:ℝ)*row27 + (9/4972:ℝ)*row31 + (9/4972:ℝ)*row38 + (41/130515:ℝ)*row41 + (9/4972:ℝ)*row45 + (421/417648:ℝ)*row48 + (4903/3132360:ℝ)*row49 + (12107/3132360:ℝ)*row50 + (251/273460:ℝ)*row57 + (617/273460:ℝ)*row58 + (325/164076:ℝ)*row63 + (283/82038:ℝ)*row64 + (1/132:ℝ)*row69 + (1/132:ℝ)*row71 + (19/14916:ℝ)*row72 + (47/7458:ℝ)*row73 + (1/132:ℝ)*row74 + (1/132:ℝ)*row76 + (1/132:ℝ)*row78 + (1/132:ℝ)*row80 + (1/132:ℝ)*row82 + (1/132:ℝ)*row84 + (1/132:ℝ)*row86

/-- Same sharp bound from subset-cardinality averages. -/
theorem average_exact_active_10_sorted {F:ℝ→ℝ}{c:Fin 10→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 10)),(c i:ℝ)≤B)
    (act:∀ i:Fin 10, B≤F (c i))(sorted:Antitone c):
    1216*M.RB univ≤1243*M.HB univ:=by
  let x:Fin 10→ℝ:=fun i=>deficit F B (c i)
  let y:Fin 10→ℝ:=fun i=>surplus F B (c i)
  let g:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetG M)
  let v:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetV M)
  have v0:v 0=0:=by
    simp [v,subsetAvg_zero,subsetV_empty M muB]
  have enum:(univ:Finset (Fin 10))=({0,1,2,3,4,5,6,7,8,9}:Finset (Fin 10)):=by decide
  have w1:subsetAvg (univ:Finset (Fin 10)) 1 (fun T=>F (top c T)-B)=(1/10:ℝ)*(y 0) + (1/10:ℝ)*(y 1) + (1/10:ℝ)*(y 2) + (1/10:ℝ)*(y 3) + (1/10:ℝ)*(y 4) + (1/10:ℝ)*(y 5) + (1/10:ℝ)*(y 6) + (1/10:ℝ)*(y 7) + (1/10:ℝ)*(y 8) + (1/10:ℝ)*(y 9):=by
    rw [averaged_rank_max c sorted F B 0]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 10)∉({1,2,3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (1:Fin 10)∉({2,3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (2:Fin 10)∉({3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (3:Fin 10)∉({4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (4:Fin 10)∉({5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (5:Fin 10)∉({6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (6:Fin 10)∉({7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (7:Fin 10)∉({8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (8:Fin 10)∉({9}:Finset (Fin 10))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v1:v 1=(1/10:ℝ)*(y 0) + (1/10:ℝ)*(y 1) + (1/10:ℝ)*(y 2) + (1/10:ℝ)*(y 3) + (1/10:ℝ)*(y 4) + (1/10:ℝ)*(y 5) + (1/10:ℝ)*(y 6) + (1/10:ℝ)*(y 7) + (1/10:ℝ)*(y 8) + (1/10:ℝ)*(y 9):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 0 (by simp)
    change v 1=subsetAvg univ 1 (fun T=>F (top c T)-B)+v 0 at H
    linarith only [H,w1,v0]
  have w2:subsetAvg (univ:Finset (Fin 10)) 2 (fun T=>F (top c T)-B)=(1/5:ℝ)*(y 0) + (8/45:ℝ)*(y 1) + (7/45:ℝ)*(y 2) + (2/15:ℝ)*(y 3) + (1/9:ℝ)*(y 4) + (4/45:ℝ)*(y 5) + (1/15:ℝ)*(y 6) + (2/45:ℝ)*(y 7) + (1/45:ℝ)*(y 8):=by
    rw [averaged_rank_max c sorted F B 1]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 10)∉({1,2,3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (1:Fin 10)∉({2,3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (2:Fin 10)∉({3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (3:Fin 10)∉({4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (4:Fin 10)∉({5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (5:Fin 10)∉({6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (6:Fin 10)∉({7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (7:Fin 10)∉({8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (8:Fin 10)∉({9}:Finset (Fin 10))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v2:v 2=(3/10:ℝ)*(y 0) + (5/18:ℝ)*(y 1) + (23/90:ℝ)*(y 2) + (7/30:ℝ)*(y 3) + (19/90:ℝ)*(y 4) + (17/90:ℝ)*(y 5) + (1/6:ℝ)*(y 6) + (13/90:ℝ)*(y 7) + (11/90:ℝ)*(y 8) + (1/10:ℝ)*(y 9):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 1 (by simp)
    change v 2=subsetAvg univ 2 (fun T=>F (top c T)-B)+v 1 at H
    linarith only [H,w2,v1]
  have w3:subsetAvg (univ:Finset (Fin 10)) 3 (fun T=>F (top c T)-B)=(3/10:ℝ)*(y 0) + (7/30:ℝ)*(y 1) + (7/40:ℝ)*(y 2) + (1/8:ℝ)*(y 3) + (1/12:ℝ)*(y 4) + (1/20:ℝ)*(y 5) + (1/40:ℝ)*(y 6) + (1/120:ℝ)*(y 7):=by
    rw [averaged_rank_max c sorted F B 2]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 10)∉({1,2,3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (1:Fin 10)∉({2,3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (2:Fin 10)∉({3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (3:Fin 10)∉({4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (4:Fin 10)∉({5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (5:Fin 10)∉({6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (6:Fin 10)∉({7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (7:Fin 10)∉({8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (8:Fin 10)∉({9}:Finset (Fin 10))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v3:v 3=(3/5:ℝ)*(y 0) + (23/45:ℝ)*(y 1) + (31/72:ℝ)*(y 2) + (43/120:ℝ)*(y 3) + (53/180:ℝ)*(y 4) + (43/180:ℝ)*(y 5) + (23/120:ℝ)*(y 6) + (11/72:ℝ)*(y 7) + (11/90:ℝ)*(y 8) + (1/10:ℝ)*(y 9):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 2 (by simp)
    change v 3=subsetAvg univ 3 (fun T=>F (top c T)-B)+v 2 at H
    linarith only [H,w3,v2]
  have w4:subsetAvg (univ:Finset (Fin 10)) 4 (fun T=>F (top c T)-B)=(2/5:ℝ)*(y 0) + (4/15:ℝ)*(y 1) + (1/6:ℝ)*(y 2) + (2/21:ℝ)*(y 3) + (1/21:ℝ)*(y 4) + (2/105:ℝ)*(y 5) + (1/210:ℝ)*(y 6):=by
    rw [averaged_rank_max c sorted F B 3]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 10)∉({1,2,3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (1:Fin 10)∉({2,3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (2:Fin 10)∉({3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (3:Fin 10)∉({4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (4:Fin 10)∉({5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (5:Fin 10)∉({6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (6:Fin 10)∉({7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (7:Fin 10)∉({8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (8:Fin 10)∉({9}:Finset (Fin 10))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v4:v 4=(y 0) + (7/9:ℝ)*(y 1) + (43/72:ℝ)*(y 2) + (127/280:ℝ)*(y 3) + (431/1260:ℝ)*(y 4) + (65/252:ℝ)*(y 5) + (11/56:ℝ)*(y 6) + (11/72:ℝ)*(y 7) + (11/90:ℝ)*(y 8) + (1/10:ℝ)*(y 9):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 3 (by simp)
    change v 4=subsetAvg univ 4 (fun T=>F (top c T)-B)+v 3 at H
    linarith only [H,w4,v3]
  have w5:subsetAvg (univ:Finset (Fin 10)) 5 (fun T=>F (top c T)-B)=(1/2:ℝ)*(y 0) + (5/18:ℝ)*(y 1) + (5/36:ℝ)*(y 2) + (5/84:ℝ)*(y 3) + (5/252:ℝ)*(y 4) + (1/252:ℝ)*(y 5):=by
    rw [averaged_rank_max c sorted F B 4]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 10)∉({1,2,3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (1:Fin 10)∉({2,3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (2:Fin 10)∉({3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (3:Fin 10)∉({4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (4:Fin 10)∉({5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (5:Fin 10)∉({6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (6:Fin 10)∉({7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (7:Fin 10)∉({8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (8:Fin 10)∉({9}:Finset (Fin 10))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v5:v 5=(3/2:ℝ)*(y 0) + (19/18:ℝ)*(y 1) + (53/72:ℝ)*(y 2) + (431/840:ℝ)*(y 3) + (38/105:ℝ)*(y 4) + (11/42:ℝ)*(y 5) + (11/56:ℝ)*(y 6) + (11/72:ℝ)*(y 7) + (11/90:ℝ)*(y 8) + (1/10:ℝ)*(y 9):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 4 (by simp)
    change v 5=subsetAvg univ 5 (fun T=>F (top c T)-B)+v 4 at H
    linarith only [H,w5,v4]
  have w6:subsetAvg (univ:Finset (Fin 10)) 6 (fun T=>F (top c T)-B)=(3/5:ℝ)*(y 0) + (4/15:ℝ)*(y 1) + (1/10:ℝ)*(y 2) + (1/35:ℝ)*(y 3) + (1/210:ℝ)*(y 4):=by
    rw [averaged_rank_max c sorted F B 5]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 10)∉({1,2,3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (1:Fin 10)∉({2,3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (2:Fin 10)∉({3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (3:Fin 10)∉({4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (4:Fin 10)∉({5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (5:Fin 10)∉({6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (6:Fin 10)∉({7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (7:Fin 10)∉({8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (8:Fin 10)∉({9}:Finset (Fin 10))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v6:v 6=(21/10:ℝ)*(y 0) + (119/90:ℝ)*(y 1) + (301/360:ℝ)*(y 2) + (13/24:ℝ)*(y 3) + (11/30:ℝ)*(y 4) + (11/42:ℝ)*(y 5) + (11/56:ℝ)*(y 6) + (11/72:ℝ)*(y 7) + (11/90:ℝ)*(y 8) + (1/10:ℝ)*(y 9):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 5 (by simp)
    change v 6=subsetAvg univ 6 (fun T=>F (top c T)-B)+v 5 at H
    linarith only [H,w6,v5]
  have w7:subsetAvg (univ:Finset (Fin 10)) 7 (fun T=>F (top c T)-B)=(7/10:ℝ)*(y 0) + (7/30:ℝ)*(y 1) + (7/120:ℝ)*(y 2) + (1/120:ℝ)*(y 3):=by
    rw [averaged_rank_max c sorted F B 6]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 10)∉({1,2,3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (1:Fin 10)∉({2,3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (2:Fin 10)∉({3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (3:Fin 10)∉({4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (4:Fin 10)∉({5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (5:Fin 10)∉({6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (6:Fin 10)∉({7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (7:Fin 10)∉({8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (8:Fin 10)∉({9}:Finset (Fin 10))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v7:v 7=(14/5:ℝ)*(y 0) + (14/9:ℝ)*(y 1) + (161/180:ℝ)*(y 2) + (11/20:ℝ)*(y 3) + (11/30:ℝ)*(y 4) + (11/42:ℝ)*(y 5) + (11/56:ℝ)*(y 6) + (11/72:ℝ)*(y 7) + (11/90:ℝ)*(y 8) + (1/10:ℝ)*(y 9):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 6 (by simp)
    change v 7=subsetAvg univ 7 (fun T=>F (top c T)-B)+v 6 at H
    linarith only [H,w7,v6]
  have w8:subsetAvg (univ:Finset (Fin 10)) 8 (fun T=>F (top c T)-B)=(4/5:ℝ)*(y 0) + (8/45:ℝ)*(y 1) + (1/45:ℝ)*(y 2):=by
    rw [averaged_rank_max c sorted F B 7]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 10)∉({1,2,3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (1:Fin 10)∉({2,3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (2:Fin 10)∉({3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (3:Fin 10)∉({4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (4:Fin 10)∉({5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (5:Fin 10)∉({6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (6:Fin 10)∉({7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (7:Fin 10)∉({8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (8:Fin 10)∉({9}:Finset (Fin 10))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v8:v 8=(18/5:ℝ)*(y 0) + (26/15:ℝ)*(y 1) + (11/12:ℝ)*(y 2) + (11/20:ℝ)*(y 3) + (11/30:ℝ)*(y 4) + (11/42:ℝ)*(y 5) + (11/56:ℝ)*(y 6) + (11/72:ℝ)*(y 7) + (11/90:ℝ)*(y 8) + (1/10:ℝ)*(y 9):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 7 (by simp)
    change v 8=subsetAvg univ 8 (fun T=>F (top c T)-B)+v 7 at H
    linarith only [H,w8,v7]
  have w9:subsetAvg (univ:Finset (Fin 10)) 9 (fun T=>F (top c T)-B)=(9/10:ℝ)*(y 0) + (1/10:ℝ)*(y 1):=by
    rw [averaged_rank_max c sorted F B 8]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 10)∉({1,2,3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (1:Fin 10)∉({2,3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (2:Fin 10)∉({3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (3:Fin 10)∉({4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (4:Fin 10)∉({5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (5:Fin 10)∉({6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (6:Fin 10)∉({7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (7:Fin 10)∉({8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (8:Fin 10)∉({9}:Finset (Fin 10))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v9:v 9=(9/2:ℝ)*(y 0) + (11/6:ℝ)*(y 1) + (11/12:ℝ)*(y 2) + (11/20:ℝ)*(y 3) + (11/30:ℝ)*(y 4) + (11/42:ℝ)*(y 5) + (11/56:ℝ)*(y 6) + (11/72:ℝ)*(y 7) + (11/90:ℝ)*(y 8) + (1/10:ℝ)*(y 9):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 8 (by simp)
    change v 9=subsetAvg univ 9 (fun T=>F (top c T)-B)+v 8 at H
    linarith only [H,w9,v8]
  have w10:subsetAvg (univ:Finset (Fin 10)) 10 (fun T=>F (top c T)-B)=(y 0):=by
    rw [averaged_rank_max c sorted F B 9]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 10)∉({1,2,3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (1:Fin 10)∉({2,3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (2:Fin 10)∉({3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (3:Fin 10)∉({4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (4:Fin 10)∉({5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (5:Fin 10)∉({6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (6:Fin 10)∉({7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (7:Fin 10)∉({8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (8:Fin 10)∉({9}:Finset (Fin 10))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v10:v 10=(11/2:ℝ)*(y 0) + (11/6:ℝ)*(y 1) + (11/12:ℝ)*(y 2) + (11/20:ℝ)*(y 3) + (11/30:ℝ)*(y 4) + (11/42:ℝ)*(y 5) + (11/56:ℝ)*(y 6) + (11/72:ℝ)*(y 7) + (11/90:ℝ)*(y 8) + (1/10:ℝ)*(y 9):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 9 (by simp)
    change v 10=subsetAvg univ 10 (fun T=>F (top c T)-B)+v 9 at H
    linarith only [H,w10,v9]
  have row0:-1*(F 0) + (x 0) + (y 0)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 0))]
  have row1:-1*B + (F 0) + (x 0)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 0:ℝ)]
  have row6:-1*(y 0) + (y 1)≤0:=by
    have Q:(c 1:ℝ)≤c 0:=by exact_mod_cast sorted (by decide : (0:Fin 10)≤1)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row10:-1*(F B) + 3*(x 1) + 2*(y 1)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 1)) (bounds 1 (mem_univ _)) muB (act 1)).2.2.2]
  have row13:-1*(y 1) + (y 2)≤0:=by
    have Q:(c 2:ℝ)≤c 1:=by exact_mod_cast sorted (by decide : (1:Fin 10)≤2)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row17:-1*(F B) + 3*(x 2) + 2*(y 2)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 2)) (bounds 2 (mem_univ _)) muB (act 2)).2.2.2]
  have row20:-1*(y 2) + (y 3)≤0:=by
    have Q:(c 3:ℝ)≤c 2:=by exact_mod_cast sorted (by decide : (2:Fin 10)≤3)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row24:-1*(F B) + 3*(x 3) + 2*(y 3)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 3)) (bounds 3 (mem_univ _)) muB (act 3)).2.2.2]
  have row27:-1*(y 3) + (y 4)≤0:=by
    have Q:(c 4:ℝ)≤c 3:=by exact_mod_cast sorted (by decide : (3:Fin 10)≤4)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row31:-1*(F B) + 3*(x 4) + 2*(y 4)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 4)) (bounds 4 (mem_univ _)) muB (act 4)).2.2.2]
  have row38:-1*(F B) + 3*(x 5) + 2*(y 5)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 5)) (bounds 5 (mem_univ _)) muB (act 5)).2.2.2]
  have row41:-1*(y 5) + (y 6)≤0:=by
    have Q:(c 6:ℝ)≤c 5:=by exact_mod_cast sorted (by decide : (5:Fin 10)≤6)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row45:-1*(F B) + 3*(x 6) + 2*(y 6)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 6)) (bounds 6 (mem_univ _)) muB (act 6)).2.2.2]
  have row48:-1*(y 6) + (y 7)≤0:=by
    have Q:(c 7:ℝ)≤c 6:=by exact_mod_cast sorted (by decide : (6:Fin 10)≤7)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row49:-1*(F 0) + (x 7) + (y 7)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 7))]
  have row50:-1*B + (F 0) + (x 7)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 7:ℝ)]
  have row57:-1*B + (F 0) + (x 8)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 8:ℝ)]
  have row58:-1*B + 2*(x 8) + (y 8)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 8)) (bounds 8 (mem_univ _)) muB (act 8)).2.2.1]
  have row63:-1*(F 0) + (x 9) + (y 9)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 9))]
  have row64:-1*B + (F 0) + (x 9)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 9:ℝ)]
  have avgX:xAvg F B c univ=(1/10:ℝ)*(x 0) + (1/10:ℝ)*(x 1) + (1/10:ℝ)*(x 2) + (1/10:ℝ)*(x 3) + (1/10:ℝ)*(x 4) + (1/10:ℝ)*(x 5) + (1/10:ℝ)*(x 6) + (1/10:ℝ)*(x 7) + (1/10:ℝ)*(x 8) + (1/10:ℝ)*(x 9):=by
    unfold xAvg average
    simp only [card_univ,Fintype.card_fin]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 10)∉({1,2,3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (1:Fin 10)∉({2,3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (2:Fin 10)∉({3,4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (3:Fin 10)∉({4,5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (4:Fin 10)∉({5,6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (5:Fin 10)∉({6,7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (6:Fin 10)∉({7,8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (7:Fin 10)∉({8,9}:Finset (Fin 10))),Finset.sum_insert (by decide : (8:Fin 10)∉({9}:Finset (Fin 10))),Finset.sum_singleton]
    norm_num [x] <;> ring
  have row69:(-1/10:ℝ)*(y 0) + (-1/10:ℝ)*(y 1) + (-1/10:ℝ)*(y 2) + (-1/10:ℝ)*(y 3) + (-1/10:ℝ)*(y 4) + (-1/10:ℝ)*(y 5) + (-1/10:ℝ)*(y 6) + (-1/10:ℝ)*(y 7) + (-1/10:ℝ)*(y 8) + (-1/10:ℝ)*(y 9) + (g 1)≤0:=by
    have A:=averaged_G_le_V M 1
    change g 1≤v 1 at A
    rw [v1] at A
    linarith only [A]
  have row71:(-3/10:ℝ)*(y 0) + (-5/18:ℝ)*(y 1) + (-23/90:ℝ)*(y 2) + (-7/30:ℝ)*(y 3) + (-19/90:ℝ)*(y 4) + (-17/90:ℝ)*(y 5) + (-1/6:ℝ)*(y 6) + (-13/90:ℝ)*(y 7) + (-11/90:ℝ)*(y 8) + (-1/10:ℝ)*(y 9) + (g 2)≤0:=by
    have A:=averaged_G_le_V M 2
    change g 2≤v 2 at A
    rw [v2] at A
    linarith only [A]
  have row72:(-1/10:ℝ)*(x 0) + (-1/10:ℝ)*(x 1) + (-1/10:ℝ)*(x 2) + (-1/10:ℝ)*(x 3) + (-1/10:ℝ)*(x 4) + (-1/10:ℝ)*(x 5) + (-1/10:ℝ)*(x 6) + (-1/10:ℝ)*(x 7) + (-1/10:ℝ)*(x 8) + (-1/10:ℝ)*(x 9) + (g 3)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 3 (by decide) (by simp)
    change g 3≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row73:(-3/5:ℝ)*(y 0) + (-23/45:ℝ)*(y 1) + (-31/72:ℝ)*(y 2) + (-43/120:ℝ)*(y 3) + (-53/180:ℝ)*(y 4) + (-43/180:ℝ)*(y 5) + (-23/120:ℝ)*(y 6) + (-11/72:ℝ)*(y 7) + (-11/90:ℝ)*(y 8) + (-1/10:ℝ)*(y 9) + (g 3)≤0:=by
    have A:=averaged_G_le_V M 3
    change g 3≤v 3 at A
    rw [v3] at A
    linarith only [A]
  have row74:(-1/10:ℝ)*(x 0) + (-1/10:ℝ)*(x 1) + (-1/10:ℝ)*(x 2) + (-1/10:ℝ)*(x 3) + (-1/10:ℝ)*(x 4) + (-1/10:ℝ)*(x 5) + (-1/10:ℝ)*(x 6) + (-1/10:ℝ)*(x 7) + (-1/10:ℝ)*(x 8) + (-1/10:ℝ)*(x 9) + (g 4)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 4 (by decide) (by simp)
    change g 4≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row76:(-1/10:ℝ)*(x 0) + (-1/10:ℝ)*(x 1) + (-1/10:ℝ)*(x 2) + (-1/10:ℝ)*(x 3) + (-1/10:ℝ)*(x 4) + (-1/10:ℝ)*(x 5) + (-1/10:ℝ)*(x 6) + (-1/10:ℝ)*(x 7) + (-1/10:ℝ)*(x 8) + (-1/10:ℝ)*(x 9) + (g 5)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 5 (by decide) (by simp)
    change g 5≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row78:(-1/10:ℝ)*(x 0) + (-1/10:ℝ)*(x 1) + (-1/10:ℝ)*(x 2) + (-1/10:ℝ)*(x 3) + (-1/10:ℝ)*(x 4) + (-1/10:ℝ)*(x 5) + (-1/10:ℝ)*(x 6) + (-1/10:ℝ)*(x 7) + (-1/10:ℝ)*(x 8) + (-1/10:ℝ)*(x 9) + (g 6)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 6 (by decide) (by simp)
    change g 6≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row80:(-1/10:ℝ)*(x 0) + (-1/10:ℝ)*(x 1) + (-1/10:ℝ)*(x 2) + (-1/10:ℝ)*(x 3) + (-1/10:ℝ)*(x 4) + (-1/10:ℝ)*(x 5) + (-1/10:ℝ)*(x 6) + (-1/10:ℝ)*(x 7) + (-1/10:ℝ)*(x 8) + (-1/10:ℝ)*(x 9) + (g 7)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 7 (by decide) (by simp)
    change g 7≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row82:(-1/10:ℝ)*(x 0) + (-1/10:ℝ)*(x 1) + (-1/10:ℝ)*(x 2) + (-1/10:ℝ)*(x 3) + (-1/10:ℝ)*(x 4) + (-1/10:ℝ)*(x 5) + (-1/10:ℝ)*(x 6) + (-1/10:ℝ)*(x 7) + (-1/10:ℝ)*(x 8) + (-1/10:ℝ)*(x 9) + (g 8)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 8 (by decide) (by simp)
    change g 8≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row84:(-1/10:ℝ)*(x 0) + (-1/10:ℝ)*(x 1) + (-1/10:ℝ)*(x 2) + (-1/10:ℝ)*(x 3) + (-1/10:ℝ)*(x 4) + (-1/10:ℝ)*(x 5) + (-1/10:ℝ)*(x 6) + (-1/10:ℝ)*(x 7) + (-1/10:ℝ)*(x 8) + (-1/10:ℝ)*(x 9) + (g 9)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 9 (by decide) (by simp)
    change g 9≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row86:(-1/10:ℝ)*(x 0) + (-1/10:ℝ)*(x 1) + (-1/10:ℝ)*(x 2) + (-1/10:ℝ)*(x 3) + (-1/10:ℝ)*(x 4) + (-1/10:ℝ)*(x 5) + (-1/10:ℝ)*(x 6) + (-1/10:ℝ)*(x 7) + (-1/10:ℝ)*(x 8) + (-1/10:ℝ)*(x 9) + (g 10)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 10 (by decide) (by simp)
    change g 10≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have cert:=avg_active_10_dual B (F B) (F 0) x y g row0 row1 row6 row10 row13 row17 row20 row24 row27 row31 row38 row41 row45 row48 row49 row50 row57 row58 row63 row64 row69 row71 row72 row73 row74 row76 row78 row80 row82 row84 row86
  have E:=averaged_E_sum M muB 10 (by simp)
  have D:=averaged_D_sum M hF muB bounds 10 (by simp)
  have eFull:subsetAvg (univ:Finset (Fin 10)) 10 (subsetE M)=subsetE M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 10)) (subsetE M)
  have dFull:subsetAvg (univ:Finset (Fin 10)) 10 (subsetD M)=subsetD M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 10)) (subsetD M)
  rw [eFull] at E
  rw [dFull] at D
  change subsetE M univ=∑ j∈range 10,v (j+1) at E
  change subsetD M univ=∑ j∈range 10,g (j+1) at D
  simp only [sum_range_succ,sum_range_zero,zero_add] at E D
  rw [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10] at E
  unfold subsetE base at E
  unfold subsetD at D
  norm_num at E D
  linarith only [E,D,cert]

#print axioms avg_active_10_dual
#print axioms average_exact_active_10_sorted
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

theorem active_10_exact_bound (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)(card:S.card=10)
    (active:∀ i∈S,B≤F (c i)):
    1216*M.RB S≤1243*M.HB S:=by
  obtain ⟨v,hv,sort⟩:=descending_enumeration c 10 S card
  have vu:(univ:Finset (Fin 10)).map v⊆U:=by rw [hv]; exact hs
  let Q:=restrictRecurrences M v vu
  have vb:∀ i∈(univ:Finset (Fin 10)),((c∘v) i:ℝ)≤B:=by
    intro i hi
    apply bounds (v i);apply hs
    rw [←hv];exact mem_map.mpr ⟨i,hi,rfl⟩
  have va:∀ i:Fin 10, B≤F ((c∘v) i):=by
    intro i;apply active (v i);rw [←hv];exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have H:=average_exact_active_10_sorted Q hF muB vb va sort
  change 1216*M.RB (univ.map v)≤1243*M.HB (univ.map v) at H
  rwa [hv] at H

theorem active_10_pruned_bound (M:Recurrences F c B U)(hF:StageShape F)
    (B0:0≤B)(bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)
    (card:(activeSet F B c S).card=10):
    1216*M.RB S≤1243*M.HB S:=by
  rcases le_or_gt B (F 0) with h|h
  · have E:=high_mean_full_eq M hF h bounds S hs
    have H:=B0.trans (hb_ge M hF S hs)
    linarith only [E,H]
  · have R:=rb_eq_prune M hF S hs
    have H:=hb_ge_prune M hF bounds S hs
    have A:=active_10_exact_bound M hF h.le bounds (activeSet F B c S) ((active_subset S).trans hs) card
      (fun i hi=>(active_mem S i).mp hi |>.2)
    linarith only [R,H,A]

theorem actual_integrable_10_active {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x→(c i:ℝ)≤(c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let G:=oneRandomStages F c x
    (activeSet F B c U).card=10 → 1216*revealedOrder G≤1243*hiddenOrder G:=by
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
  have H:=active_10_pruned_bound Q shape (NNReal.coe_nonneg _) ub U Subset.rfl card
  change 1216*revTest G id (insert b (insert x U))≤1243*hidSet G (insert b (insert x U)) at H
  have E:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by
    ext i; simp [U];tauto
  rw [E] at H
  change 1216*revealedOrder G≤1243*hiddenOrder G
  simpa [revTest,hidSet,revealedOrder,hiddenOrder] using H

#print axioms active_10_exact_bound
#print axioms active_10_pruned_bound
#print axioms actual_integrable_10_active


end
end HeterogeneousSure
end OrderValue
