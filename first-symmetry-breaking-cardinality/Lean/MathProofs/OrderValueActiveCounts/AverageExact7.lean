import MathProofs.OrderValueActiveCounts.AverageActiveRecurrences
import MathProofs.OrderValueActiveCounts.SortedRecurrences
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0

/-- Rational finite-dimensional dual; abstract variables avoid
unfolding the stopping recurrences in the algebraic proof. -/
theorem avg_active_7_dual (B C μ:ℝ)(x y:Fin 7→ℝ)(g:ℕ→ℝ)
    (row0:-1*μ + (x 0) + (y 0)≤0)
    (row2:-1*B + 2*(x 0) + (y 0)≤0)
    (row3:-1*C + 3*(x 0) + 2*(y 0)≤0)
    (row6:-1*(y 0) + (y 1)≤0)
    (row10:-1*C + 3*(x 1) + 2*(y 1)≤0)
    (row14:-1*μ + (x 2) + (y 2)≤0)
    (row17:-1*C + 3*(x 2) + 2*(y 2)≤0)
    (row23:-1*B + 2*(x 3) + (y 3)≤0)
    (row24:-1*C + 3*(x 3) + 2*(y 3)≤0)
    (row30:-1*B + 2*(x 4) + (y 4)≤0)
    (row31:-1*C + 3*(x 4) + 2*(y 4)≤0)
    (row36:-1*B + μ + (x 5)≤0)
    (row37:-1*B + 2*(x 5) + (y 5)≤0)
    (row43:-1*B + μ + (x 6)≤0)
    (row45:-1*C + 3*(x 6) + 2*(y 6)≤0)
    (row48:(-1/7:ℝ)*(y 0) + (-1/7:ℝ)*(y 1) + (-1/7:ℝ)*(y 2) + (-1/7:ℝ)*(y 3) + (-1/7:ℝ)*(y 4) + (-1/7:ℝ)*(y 5) + (-1/7:ℝ)*(y 6) + (g 1)≤0)
    (row50:(-3/7:ℝ)*(y 0) + (-8/21:ℝ)*(y 1) + (-1/3:ℝ)*(y 2) + (-2/7:ℝ)*(y 3) + (-5/21:ℝ)*(y 4) + (-4/21:ℝ)*(y 5) + (-1/7:ℝ)*(y 6) + (g 2)≤0)
    (row51:(-1/7:ℝ)*(x 0) + (-1/7:ℝ)*(x 1) + (-1/7:ℝ)*(x 2) + (-1/7:ℝ)*(x 3) + (-1/7:ℝ)*(x 4) + (-1/7:ℝ)*(x 5) + (-1/7:ℝ)*(x 6) + (g 3)≤0)
    (row52:(-6/7:ℝ)*(y 0) + (-2/3:ℝ)*(y 1) + (-53/105:ℝ)*(y 2) + (-13/35:ℝ)*(y 3) + (-4/15:ℝ)*(y 4) + (-4/21:ℝ)*(y 5) + (-1/7:ℝ)*(y 6) + (g 3)≤0)
    (row53:(-1/7:ℝ)*(x 0) + (-1/7:ℝ)*(x 1) + (-1/7:ℝ)*(x 2) + (-1/7:ℝ)*(x 3) + (-1/7:ℝ)*(x 4) + (-1/7:ℝ)*(x 5) + (-1/7:ℝ)*(x 6) + (g 4)≤0)
    (row55:(-1/7:ℝ)*(x 0) + (-1/7:ℝ)*(x 1) + (-1/7:ℝ)*(x 2) + (-1/7:ℝ)*(x 3) + (-1/7:ℝ)*(x 4) + (-1/7:ℝ)*(x 5) + (-1/7:ℝ)*(x 6) + (g 5)≤0)
    (row57:(-1/7:ℝ)*(x 0) + (-1/7:ℝ)*(x 1) + (-1/7:ℝ)*(x 2) + (-1/7:ℝ)*(x 3) + (-1/7:ℝ)*(x 4) + (-1/7:ℝ)*(x 5) + (-1/7:ℝ)*(x 6) + (g 6)≤0)
    (row59:(-1/7:ℝ)*(x 0) + (-1/7:ℝ)*(x 1) + (-1/7:ℝ)*(x 2) + (-1/7:ℝ)*(x 3) + (-1/7:ℝ)*(x 4) + (-1/7:ℝ)*(x 5) + (-1/7:ℝ)*(x 6) + (g 7)≤0)
    : (-9/676:ℝ)*B + (-9/676:ℝ)*C + (-3/676:ℝ)*(y 0) + (-3/1352:ℝ)*(y 1) + (-9/6760:ℝ)*(y 2) + (-3/3380:ℝ)*(y 3) + (-3/4732:ℝ)*(y 4) + (-9/18928:ℝ)*(y 5) + (-1/2704:ℝ)*(y 6) + (1/72:ℝ)*(g 1) + (1/72:ℝ)*(g 2) + (1/72:ℝ)*(g 3) + (1/72:ℝ)*(g 4) + (1/72:ℝ)*(g 5) + (1/72:ℝ)*(g 6) + (1/72:ℝ)*(g 7)≤0:=by
    linear_combination (1373/567840:ℝ)*row0 + (311/189280:ℝ)*row2 + (2161/1703520:ℝ)*row3 + (3/4732:ℝ)*row6 + (15/4732:ℝ)*row10 + (1/845:ℝ)*row14 + (197/70980:ℝ)*row17 + (11/17745:ℝ)*row23 + (587/212940:ℝ)*row24 + (1/364:ℝ)*row30 + (19/14196:ℝ)*row31 + (1/9464:ℝ)*row36 + (89/18928:ℝ)*row37 + (397/113568:ℝ)*row43 + (683/340704:ℝ)*row45 + (1/72:ℝ)*row48 + (1/72:ℝ)*row50 + (67/6084:ℝ)*row51 + (35/12168:ℝ)*row52 + (1/72:ℝ)*row53 + (1/72:ℝ)*row55 + (1/72:ℝ)*row57 + (1/72:ℝ)*row59

/-- Same sharp bound from subset-cardinality averages. -/
theorem average_exact_active_7_sorted {F:ℝ→ℝ}{c:Fin 7→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 7)),(c i:ℝ)≤B)
    (act:∀ i:Fin 7, B≤F (c i))(sorted:Antitone c):
    329*M.RB univ≤338*M.HB univ:=by
  let x:Fin 7→ℝ:=fun i=>deficit F B (c i)
  let y:Fin 7→ℝ:=fun i=>surplus F B (c i)
  let g:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetG M)
  let v:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetV M)
  have v0:v 0=0:=by
    simp [v,subsetAvg_zero,subsetV_empty M muB]
  have enum:(univ:Finset (Fin 7))=({0,1,2,3,4,5,6}:Finset (Fin 7)):=by decide
  have w1:subsetAvg (univ:Finset (Fin 7)) 1 (fun T=>F (top c T)-B)=(1/7:ℝ)*(y 0) + (1/7:ℝ)*(y 1) + (1/7:ℝ)*(y 2) + (1/7:ℝ)*(y 3) + (1/7:ℝ)*(y 4) + (1/7:ℝ)*(y 5) + (1/7:ℝ)*(y 6):=by
    rw [averaged_rank_max c sorted F B 0]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 7)∉({1,2,3,4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (1:Fin 7)∉({2,3,4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (2:Fin 7)∉({3,4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (3:Fin 7)∉({4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (4:Fin 7)∉({5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (5:Fin 7)∉({6}:Finset (Fin 7))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v1:v 1=(1/7:ℝ)*(y 0) + (1/7:ℝ)*(y 1) + (1/7:ℝ)*(y 2) + (1/7:ℝ)*(y 3) + (1/7:ℝ)*(y 4) + (1/7:ℝ)*(y 5) + (1/7:ℝ)*(y 6):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 0 (by simp)
    change v 1=subsetAvg univ 1 (fun T=>F (top c T)-B)+v 0 at H
    linarith only [H,w1,v0]
  have w2:subsetAvg (univ:Finset (Fin 7)) 2 (fun T=>F (top c T)-B)=(2/7:ℝ)*(y 0) + (5/21:ℝ)*(y 1) + (4/21:ℝ)*(y 2) + (1/7:ℝ)*(y 3) + (2/21:ℝ)*(y 4) + (1/21:ℝ)*(y 5):=by
    rw [averaged_rank_max c sorted F B 1]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 7)∉({1,2,3,4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (1:Fin 7)∉({2,3,4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (2:Fin 7)∉({3,4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (3:Fin 7)∉({4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (4:Fin 7)∉({5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (5:Fin 7)∉({6}:Finset (Fin 7))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v2:v 2=(3/7:ℝ)*(y 0) + (8/21:ℝ)*(y 1) + (1/3:ℝ)*(y 2) + (2/7:ℝ)*(y 3) + (5/21:ℝ)*(y 4) + (4/21:ℝ)*(y 5) + (1/7:ℝ)*(y 6):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 1 (by simp)
    change v 2=subsetAvg univ 2 (fun T=>F (top c T)-B)+v 1 at H
    linarith only [H,w2,v1]
  have w3:subsetAvg (univ:Finset (Fin 7)) 3 (fun T=>F (top c T)-B)=(3/7:ℝ)*(y 0) + (2/7:ℝ)*(y 1) + (6/35:ℝ)*(y 2) + (3/35:ℝ)*(y 3) + (1/35:ℝ)*(y 4):=by
    rw [averaged_rank_max c sorted F B 2]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 7)∉({1,2,3,4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (1:Fin 7)∉({2,3,4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (2:Fin 7)∉({3,4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (3:Fin 7)∉({4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (4:Fin 7)∉({5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (5:Fin 7)∉({6}:Finset (Fin 7))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v3:v 3=(6/7:ℝ)*(y 0) + (2/3:ℝ)*(y 1) + (53/105:ℝ)*(y 2) + (13/35:ℝ)*(y 3) + (4/15:ℝ)*(y 4) + (4/21:ℝ)*(y 5) + (1/7:ℝ)*(y 6):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 2 (by simp)
    change v 3=subsetAvg univ 3 (fun T=>F (top c T)-B)+v 2 at H
    linarith only [H,w3,v2]
  have w4:subsetAvg (univ:Finset (Fin 7)) 4 (fun T=>F (top c T)-B)=(4/7:ℝ)*(y 0) + (2/7:ℝ)*(y 1) + (4/35:ℝ)*(y 2) + (1/35:ℝ)*(y 3):=by
    rw [averaged_rank_max c sorted F B 3]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 7)∉({1,2,3,4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (1:Fin 7)∉({2,3,4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (2:Fin 7)∉({3,4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (3:Fin 7)∉({4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (4:Fin 7)∉({5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (5:Fin 7)∉({6}:Finset (Fin 7))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v4:v 4=(10/7:ℝ)*(y 0) + (20/21:ℝ)*(y 1) + (13/21:ℝ)*(y 2) + (2/5:ℝ)*(y 3) + (4/15:ℝ)*(y 4) + (4/21:ℝ)*(y 5) + (1/7:ℝ)*(y 6):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 3 (by simp)
    change v 4=subsetAvg univ 4 (fun T=>F (top c T)-B)+v 3 at H
    linarith only [H,w4,v3]
  have w5:subsetAvg (univ:Finset (Fin 7)) 5 (fun T=>F (top c T)-B)=(5/7:ℝ)*(y 0) + (5/21:ℝ)*(y 1) + (1/21:ℝ)*(y 2):=by
    rw [averaged_rank_max c sorted F B 4]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 7)∉({1,2,3,4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (1:Fin 7)∉({2,3,4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (2:Fin 7)∉({3,4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (3:Fin 7)∉({4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (4:Fin 7)∉({5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (5:Fin 7)∉({6}:Finset (Fin 7))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v5:v 5=(15/7:ℝ)*(y 0) + (25/21:ℝ)*(y 1) + (2/3:ℝ)*(y 2) + (2/5:ℝ)*(y 3) + (4/15:ℝ)*(y 4) + (4/21:ℝ)*(y 5) + (1/7:ℝ)*(y 6):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 4 (by simp)
    change v 5=subsetAvg univ 5 (fun T=>F (top c T)-B)+v 4 at H
    linarith only [H,w5,v4]
  have w6:subsetAvg (univ:Finset (Fin 7)) 6 (fun T=>F (top c T)-B)=(6/7:ℝ)*(y 0) + (1/7:ℝ)*(y 1):=by
    rw [averaged_rank_max c sorted F B 5]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 7)∉({1,2,3,4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (1:Fin 7)∉({2,3,4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (2:Fin 7)∉({3,4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (3:Fin 7)∉({4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (4:Fin 7)∉({5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (5:Fin 7)∉({6}:Finset (Fin 7))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v6:v 6=3*(y 0) + (4/3:ℝ)*(y 1) + (2/3:ℝ)*(y 2) + (2/5:ℝ)*(y 3) + (4/15:ℝ)*(y 4) + (4/21:ℝ)*(y 5) + (1/7:ℝ)*(y 6):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 5 (by simp)
    change v 6=subsetAvg univ 6 (fun T=>F (top c T)-B)+v 5 at H
    linarith only [H,w6,v5]
  have w7:subsetAvg (univ:Finset (Fin 7)) 7 (fun T=>F (top c T)-B)=(y 0):=by
    rw [averaged_rank_max c sorted F B 6]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 7)∉({1,2,3,4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (1:Fin 7)∉({2,3,4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (2:Fin 7)∉({3,4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (3:Fin 7)∉({4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (4:Fin 7)∉({5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (5:Fin 7)∉({6}:Finset (Fin 7))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v7:v 7=4*(y 0) + (4/3:ℝ)*(y 1) + (2/3:ℝ)*(y 2) + (2/5:ℝ)*(y 3) + (4/15:ℝ)*(y 4) + (4/21:ℝ)*(y 5) + (1/7:ℝ)*(y 6):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 6 (by simp)
    change v 7=subsetAvg univ 7 (fun T=>F (top c T)-B)+v 6 at H
    linarith only [H,w7,v6]
  have row0:-1*(F 0) + (x 0) + (y 0)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 0))]
  have row2:-1*B + 2*(x 0) + (y 0)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 0)) (bounds 0 (mem_univ _)) muB (act 0)).2.2.1]
  have row3:-1*(F B) + 3*(x 0) + 2*(y 0)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 0)) (bounds 0 (mem_univ _)) muB (act 0)).2.2.2]
  have row6:-1*(y 0) + (y 1)≤0:=by
    have Q:(c 1:ℝ)≤c 0:=by exact_mod_cast sorted (by decide : (0:Fin 7)≤1)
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
  have row23:-1*B + 2*(x 3) + (y 3)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 3)) (bounds 3 (mem_univ _)) muB (act 3)).2.2.1]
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
  have row43:-1*B + (F 0) + (x 6)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 6:ℝ)]
  have row45:-1*(F B) + 3*(x 6) + 2*(y 6)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 6)) (bounds 6 (mem_univ _)) muB (act 6)).2.2.2]
  have avgX:xAvg F B c univ=(1/7:ℝ)*(x 0) + (1/7:ℝ)*(x 1) + (1/7:ℝ)*(x 2) + (1/7:ℝ)*(x 3) + (1/7:ℝ)*(x 4) + (1/7:ℝ)*(x 5) + (1/7:ℝ)*(x 6):=by
    unfold xAvg average
    simp only [card_univ,Fintype.card_fin]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 7)∉({1,2,3,4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (1:Fin 7)∉({2,3,4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (2:Fin 7)∉({3,4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (3:Fin 7)∉({4,5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (4:Fin 7)∉({5,6}:Finset (Fin 7))),Finset.sum_insert (by decide : (5:Fin 7)∉({6}:Finset (Fin 7))),Finset.sum_singleton]
    norm_num [x] <;> ring
  have row48:(-1/7:ℝ)*(y 0) + (-1/7:ℝ)*(y 1) + (-1/7:ℝ)*(y 2) + (-1/7:ℝ)*(y 3) + (-1/7:ℝ)*(y 4) + (-1/7:ℝ)*(y 5) + (-1/7:ℝ)*(y 6) + (g 1)≤0:=by
    have A:=averaged_G_le_V M 1
    change g 1≤v 1 at A
    rw [v1] at A
    linarith only [A]
  have row50:(-3/7:ℝ)*(y 0) + (-8/21:ℝ)*(y 1) + (-1/3:ℝ)*(y 2) + (-2/7:ℝ)*(y 3) + (-5/21:ℝ)*(y 4) + (-4/21:ℝ)*(y 5) + (-1/7:ℝ)*(y 6) + (g 2)≤0:=by
    have A:=averaged_G_le_V M 2
    change g 2≤v 2 at A
    rw [v2] at A
    linarith only [A]
  have row51:(-1/7:ℝ)*(x 0) + (-1/7:ℝ)*(x 1) + (-1/7:ℝ)*(x 2) + (-1/7:ℝ)*(x 3) + (-1/7:ℝ)*(x 4) + (-1/7:ℝ)*(x 5) + (-1/7:ℝ)*(x 6) + (g 3)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 3 (by decide) (by simp)
    change g 3≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row52:(-6/7:ℝ)*(y 0) + (-2/3:ℝ)*(y 1) + (-53/105:ℝ)*(y 2) + (-13/35:ℝ)*(y 3) + (-4/15:ℝ)*(y 4) + (-4/21:ℝ)*(y 5) + (-1/7:ℝ)*(y 6) + (g 3)≤0:=by
    have A:=averaged_G_le_V M 3
    change g 3≤v 3 at A
    rw [v3] at A
    linarith only [A]
  have row53:(-1/7:ℝ)*(x 0) + (-1/7:ℝ)*(x 1) + (-1/7:ℝ)*(x 2) + (-1/7:ℝ)*(x 3) + (-1/7:ℝ)*(x 4) + (-1/7:ℝ)*(x 5) + (-1/7:ℝ)*(x 6) + (g 4)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 4 (by decide) (by simp)
    change g 4≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row55:(-1/7:ℝ)*(x 0) + (-1/7:ℝ)*(x 1) + (-1/7:ℝ)*(x 2) + (-1/7:ℝ)*(x 3) + (-1/7:ℝ)*(x 4) + (-1/7:ℝ)*(x 5) + (-1/7:ℝ)*(x 6) + (g 5)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 5 (by decide) (by simp)
    change g 5≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row57:(-1/7:ℝ)*(x 0) + (-1/7:ℝ)*(x 1) + (-1/7:ℝ)*(x 2) + (-1/7:ℝ)*(x 3) + (-1/7:ℝ)*(x 4) + (-1/7:ℝ)*(x 5) + (-1/7:ℝ)*(x 6) + (g 6)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 6 (by decide) (by simp)
    change g 6≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row59:(-1/7:ℝ)*(x 0) + (-1/7:ℝ)*(x 1) + (-1/7:ℝ)*(x 2) + (-1/7:ℝ)*(x 3) + (-1/7:ℝ)*(x 4) + (-1/7:ℝ)*(x 5) + (-1/7:ℝ)*(x 6) + (g 7)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 7 (by decide) (by simp)
    change g 7≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have cert:=avg_active_7_dual B (F B) (F 0) x y g row0 row2 row3 row6 row10 row14 row17 row23 row24 row30 row31 row36 row37 row43 row45 row48 row50 row51 row52 row53 row55 row57 row59
  have E:=averaged_E_sum M muB 7 (by simp)
  have D:=averaged_D_sum M hF muB bounds 7 (by simp)
  have eFull:subsetAvg (univ:Finset (Fin 7)) 7 (subsetE M)=subsetE M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 7)) (subsetE M)
  have dFull:subsetAvg (univ:Finset (Fin 7)) 7 (subsetD M)=subsetD M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 7)) (subsetD M)
  rw [eFull] at E
  rw [dFull] at D
  change subsetE M univ=∑ j∈range 7,v (j+1) at E
  change subsetD M univ=∑ j∈range 7,g (j+1) at D
  simp only [sum_range_succ,sum_range_zero,zero_add] at E D
  rw [v1,v2,v3,v4,v5,v6,v7] at E
  unfold subsetE base at E
  unfold subsetD at D
  norm_num at E D
  linarith only [E,D,cert]

#print axioms avg_active_7_dual
#print axioms average_exact_active_7_sorted
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

theorem active_7_exact_bound (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)(card:S.card=7)
    (active:∀ i∈S,B≤F (c i)):
    329*M.RB S≤338*M.HB S:=by
  obtain ⟨v,hv,sort⟩:=descending_enumeration c 7 S card
  have vu:(univ:Finset (Fin 7)).map v⊆U:=by rw [hv]; exact hs
  let Q:=restrictRecurrences M v vu
  have vb:∀ i∈(univ:Finset (Fin 7)),((c∘v) i:ℝ)≤B:=by
    intro i hi
    apply bounds (v i);apply hs
    rw [←hv];exact mem_map.mpr ⟨i,hi,rfl⟩
  have va:∀ i:Fin 7, B≤F ((c∘v) i):=by
    intro i;apply active (v i);rw [←hv];exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have H:=average_exact_active_7_sorted Q hF muB vb va sort
  change 329*M.RB (univ.map v)≤338*M.HB (univ.map v) at H
  rwa [hv] at H

theorem active_7_pruned_bound (M:Recurrences F c B U)(hF:StageShape F)
    (B0:0≤B)(bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)
    (card:(activeSet F B c S).card=7):
    329*M.RB S≤338*M.HB S:=by
  rcases le_or_gt B (F 0) with h|h
  · have E:=high_mean_full_eq M hF h bounds S hs
    have H:=B0.trans (hb_ge M hF S hs)
    linarith only [E,H]
  · have R:=rb_eq_prune M hF S hs
    have H:=hb_ge_prune M hF bounds S hs
    have A:=active_7_exact_bound M hF h.le bounds (activeSet F B c S) ((active_subset S).trans hs) card
      (fun i hi=>(active_mem S i).mp hi |>.2)
    linarith only [R,H,A]

theorem actual_integrable_7_active {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x→(c i:ℝ)≤(c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let G:=oneRandomStages F c x
    (activeSet F B c U).card=7 → 329*revealedOrder G≤338*hiddenOrder G:=by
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
  have H:=active_7_pruned_bound Q shape (NNReal.coe_nonneg _) ub U Subset.rfl card
  change 329*revTest G id (insert b (insert x U))≤338*hidSet G (insert b (insert x U)) at H
  have E:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by
    ext i; simp [U];tauto
  rw [E] at H
  change 329*revealedOrder G≤338*hiddenOrder G
  simpa [revTest,hidSet,revealedOrder,hiddenOrder] using H

#print axioms active_7_exact_bound
#print axioms active_7_pruned_bound
#print axioms actual_integrable_7_active


end
end HeterogeneousSure
end OrderValue
