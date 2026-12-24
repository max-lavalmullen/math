import MathProofs.OrderValueActiveCounts.AverageActiveRecurrences
import MathProofs.OrderValueActiveCounts.SortedRecurrences
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0

/-- Rational finite-dimensional dual; abstract variables avoid
unfolding the stopping recurrences in the algebraic proof. -/
theorem avg_active_6_dual (B C μ:ℝ)(x y:Fin 6→ℝ)(g:ℕ→ℝ)
    (row0:-1*μ + (x 0) + (y 0)≤0)
    (row2:-1*B + 2*(x 0) + (y 0)≤0)
    (row6:-1*(y 0) + (y 1)≤0)
    (row9:-1*B + 2*(x 1) + (y 1)≤0)
    (row10:-1*C + 3*(x 1) + 2*(y 1)≤0)
    (row14:-1*μ + (x 2) + (y 2)≤0)
    (row17:-1*C + 3*(x 2) + 2*(y 2)≤0)
    (row22:-1*B + μ + (x 3)≤0)
    (row24:-1*C + 3*(x 3) + 2*(y 3)≤0)
    (row29:-1*B + μ + (x 4)≤0)
    (row31:-1*C + 3*(x 4) + 2*(y 4)≤0)
    (row36:-1*B + μ + (x 5)≤0)
    (row38:-1*C + 3*(x 5) + 2*(y 5)≤0)
    (row41:(-1/6:ℝ)*(y 0) + (-1/6:ℝ)*(y 1) + (-1/6:ℝ)*(y 2) + (-1/6:ℝ)*(y 3) + (-1/6:ℝ)*(y 4) + (-1/6:ℝ)*(y 5) + (g 1)≤0)
    (row43:(-1/2:ℝ)*(y 0) + (-13/30:ℝ)*(y 1) + (-11/30:ℝ)*(y 2) + (-3/10:ℝ)*(y 3) + (-7/30:ℝ)*(y 4) + (-1/6:ℝ)*(y 5) + (g 2)≤0)
    (row44:(-1/6:ℝ)*(x 0) + (-1/6:ℝ)*(x 1) + (-1/6:ℝ)*(x 2) + (-1/6:ℝ)*(x 3) + (-1/6:ℝ)*(x 4) + (-1/6:ℝ)*(x 5) + (g 3)≤0)
    (row46:(-1/6:ℝ)*(x 0) + (-1/6:ℝ)*(x 1) + (-1/6:ℝ)*(x 2) + (-1/6:ℝ)*(x 3) + (-1/6:ℝ)*(x 4) + (-1/6:ℝ)*(x 5) + (g 4)≤0)
    (row48:(-1/6:ℝ)*(x 0) + (-1/6:ℝ)*(x 1) + (-1/6:ℝ)*(x 2) + (-1/6:ℝ)*(x 3) + (-1/6:ℝ)*(x 4) + (-1/6:ℝ)*(x 5) + (g 5)≤0)
    (row50:(-1/6:ℝ)*(x 0) + (-1/6:ℝ)*(x 1) + (-1/6:ℝ)*(x 2) + (-1/6:ℝ)*(x 3) + (-1/6:ℝ)*(x 4) + (-1/6:ℝ)*(x 5) + (g 6)≤0)
    : (-1/70:ℝ)*B + (-1/70:ℝ)*C + (-1/210:ℝ)*(y 0) + (-1/420:ℝ)*(y 1) + (-1/700:ℝ)*(y 2) + (-1/1050:ℝ)*(y 3) + (-1/1470:ℝ)*(y 4) + (-1/1960:ℝ)*(y 5) + (1/56:ℝ)*(g 1) + (1/56:ℝ)*(g 2) + (1/56:ℝ)*(g 3) + (1/56:ℝ)*(g 4) + (1/56:ℝ)*(g 5) + (1/56:ℝ)*(g 6)≤0:=by
    linear_combination (53/8400:ℝ)*row0 + (47/16800:ℝ)*row2 + (11/5600:ℝ)*row6 + (79/16800:ℝ)*row9 + (1/1200:ℝ)*row10 + (1/2100:ℝ)*row14 + (2/525:ℝ)*row17 + (1/1200:ℝ)*row22 + (31/8400:ℝ)*row24 + (13/5880:ℝ)*row29 + (19/5880:ℝ)*row31 + (11/2940:ℝ)*row36 + (2/735:ℝ)*row38 + (1/56:ℝ)*row41 + (1/56:ℝ)*row43 + (1/56:ℝ)*row44 + (1/56:ℝ)*row46 + (1/56:ℝ)*row48 + (1/56:ℝ)*row50

/-- Same sharp bound from subset-cardinality averages. -/
theorem average_exact_active_6_sorted {F:ℝ→ℝ}{c:Fin 6→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 6)),(c i:ℝ)≤B)
    (act:∀ i:Fin 6, B≤F (c i))(sorted:Antitone c):
    34*M.RB univ≤35*M.HB univ:=by
  let x:Fin 6→ℝ:=fun i=>deficit F B (c i)
  let y:Fin 6→ℝ:=fun i=>surplus F B (c i)
  let g:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetG M)
  let v:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetV M)
  have v0:v 0=0:=by
    simp [v,subsetAvg_zero,subsetV_empty M muB]
  have enum:(univ:Finset (Fin 6))=({0,1,2,3,4,5}:Finset (Fin 6)):=by decide
  have w1:subsetAvg (univ:Finset (Fin 6)) 1 (fun T=>F (top c T)-B)=(1/6:ℝ)*(y 0) + (1/6:ℝ)*(y 1) + (1/6:ℝ)*(y 2) + (1/6:ℝ)*(y 3) + (1/6:ℝ)*(y 4) + (1/6:ℝ)*(y 5):=by
    rw [averaged_rank_max c sorted F B 0]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 6)∉({1,2,3,4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (1:Fin 6)∉({2,3,4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (2:Fin 6)∉({3,4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (3:Fin 6)∉({4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (4:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v1:v 1=(1/6:ℝ)*(y 0) + (1/6:ℝ)*(y 1) + (1/6:ℝ)*(y 2) + (1/6:ℝ)*(y 3) + (1/6:ℝ)*(y 4) + (1/6:ℝ)*(y 5):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 0 (by simp)
    change v 1=subsetAvg univ 1 (fun T=>F (top c T)-B)+v 0 at H
    linarith only [H,w1,v0]
  have w2:subsetAvg (univ:Finset (Fin 6)) 2 (fun T=>F (top c T)-B)=(1/3:ℝ)*(y 0) + (4/15:ℝ)*(y 1) + (1/5:ℝ)*(y 2) + (2/15:ℝ)*(y 3) + (1/15:ℝ)*(y 4):=by
    rw [averaged_rank_max c sorted F B 1]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 6)∉({1,2,3,4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (1:Fin 6)∉({2,3,4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (2:Fin 6)∉({3,4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (3:Fin 6)∉({4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (4:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v2:v 2=(1/2:ℝ)*(y 0) + (13/30:ℝ)*(y 1) + (11/30:ℝ)*(y 2) + (3/10:ℝ)*(y 3) + (7/30:ℝ)*(y 4) + (1/6:ℝ)*(y 5):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 1 (by simp)
    change v 2=subsetAvg univ 2 (fun T=>F (top c T)-B)+v 1 at H
    linarith only [H,w2,v1]
  have w3:subsetAvg (univ:Finset (Fin 6)) 3 (fun T=>F (top c T)-B)=(1/2:ℝ)*(y 0) + (3/10:ℝ)*(y 1) + (3/20:ℝ)*(y 2) + (1/20:ℝ)*(y 3):=by
    rw [averaged_rank_max c sorted F B 2]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 6)∉({1,2,3,4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (1:Fin 6)∉({2,3,4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (2:Fin 6)∉({3,4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (3:Fin 6)∉({4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (4:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v3:v 3=(y 0) + (11/15:ℝ)*(y 1) + (31/60:ℝ)*(y 2) + (7/20:ℝ)*(y 3) + (7/30:ℝ)*(y 4) + (1/6:ℝ)*(y 5):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 2 (by simp)
    change v 3=subsetAvg univ 3 (fun T=>F (top c T)-B)+v 2 at H
    linarith only [H,w3,v2]
  have w4:subsetAvg (univ:Finset (Fin 6)) 4 (fun T=>F (top c T)-B)=(2/3:ℝ)*(y 0) + (4/15:ℝ)*(y 1) + (1/15:ℝ)*(y 2):=by
    rw [averaged_rank_max c sorted F B 3]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 6)∉({1,2,3,4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (1:Fin 6)∉({2,3,4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (2:Fin 6)∉({3,4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (3:Fin 6)∉({4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (4:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v4:v 4=(5/3:ℝ)*(y 0) + (y 1) + (7/12:ℝ)*(y 2) + (7/20:ℝ)*(y 3) + (7/30:ℝ)*(y 4) + (1/6:ℝ)*(y 5):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 3 (by simp)
    change v 4=subsetAvg univ 4 (fun T=>F (top c T)-B)+v 3 at H
    linarith only [H,w4,v3]
  have w5:subsetAvg (univ:Finset (Fin 6)) 5 (fun T=>F (top c T)-B)=(5/6:ℝ)*(y 0) + (1/6:ℝ)*(y 1):=by
    rw [averaged_rank_max c sorted F B 4]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 6)∉({1,2,3,4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (1:Fin 6)∉({2,3,4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (2:Fin 6)∉({3,4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (3:Fin 6)∉({4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (4:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v5:v 5=(5/2:ℝ)*(y 0) + (7/6:ℝ)*(y 1) + (7/12:ℝ)*(y 2) + (7/20:ℝ)*(y 3) + (7/30:ℝ)*(y 4) + (1/6:ℝ)*(y 5):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 4 (by simp)
    change v 5=subsetAvg univ 5 (fun T=>F (top c T)-B)+v 4 at H
    linarith only [H,w5,v4]
  have w6:subsetAvg (univ:Finset (Fin 6)) 6 (fun T=>F (top c T)-B)=(y 0):=by
    rw [averaged_rank_max c sorted F B 5]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 6)∉({1,2,3,4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (1:Fin 6)∉({2,3,4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (2:Fin 6)∉({3,4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (3:Fin 6)∉({4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (4:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v6:v 6=(7/2:ℝ)*(y 0) + (7/6:ℝ)*(y 1) + (7/12:ℝ)*(y 2) + (7/20:ℝ)*(y 3) + (7/30:ℝ)*(y 4) + (1/6:ℝ)*(y 5):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 5 (by simp)
    change v 6=subsetAvg univ 6 (fun T=>F (top c T)-B)+v 5 at H
    linarith only [H,w6,v5]
  have row0:-1*(F 0) + (x 0) + (y 0)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 0))]
  have row2:-1*B + 2*(x 0) + (y 0)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 0)) (bounds 0 (mem_univ _)) muB (act 0)).2.2.1]
  have row6:-1*(y 0) + (y 1)≤0:=by
    have Q:(c 1:ℝ)≤c 0:=by exact_mod_cast sorted (by decide : (0:Fin 6)≤1)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row9:-1*B + 2*(x 1) + (y 1)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 1)) (bounds 1 (mem_univ _)) muB (act 1)).2.2.1]
  have row10:-1*(F B) + 3*(x 1) + 2*(y 1)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 1)) (bounds 1 (mem_univ _)) muB (act 1)).2.2.2]
  have row14:-1*(F 0) + (x 2) + (y 2)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 2))]
  have row17:-1*(F B) + 3*(x 2) + 2*(y 2)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 2)) (bounds 2 (mem_univ _)) muB (act 2)).2.2.2]
  have row22:-1*B + (F 0) + (x 3)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 3:ℝ)]
  have row24:-1*(F B) + 3*(x 3) + 2*(y 3)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 3)) (bounds 3 (mem_univ _)) muB (act 3)).2.2.2]
  have row29:-1*B + (F 0) + (x 4)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 4:ℝ)]
  have row31:-1*(F B) + 3*(x 4) + 2*(y 4)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 4)) (bounds 4 (mem_univ _)) muB (act 4)).2.2.2]
  have row36:-1*B + (F 0) + (x 5)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 5:ℝ)]
  have row38:-1*(F B) + 3*(x 5) + 2*(y 5)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 5)) (bounds 5 (mem_univ _)) muB (act 5)).2.2.2]
  have avgX:xAvg F B c univ=(1/6:ℝ)*(x 0) + (1/6:ℝ)*(x 1) + (1/6:ℝ)*(x 2) + (1/6:ℝ)*(x 3) + (1/6:ℝ)*(x 4) + (1/6:ℝ)*(x 5):=by
    unfold xAvg average
    simp only [card_univ,Fintype.card_fin]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 6)∉({1,2,3,4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (1:Fin 6)∉({2,3,4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (2:Fin 6)∉({3,4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (3:Fin 6)∉({4,5}:Finset (Fin 6))),Finset.sum_insert (by decide : (4:Fin 6)∉({5}:Finset (Fin 6))),Finset.sum_singleton]
    norm_num [x] <;> ring
  have row41:(-1/6:ℝ)*(y 0) + (-1/6:ℝ)*(y 1) + (-1/6:ℝ)*(y 2) + (-1/6:ℝ)*(y 3) + (-1/6:ℝ)*(y 4) + (-1/6:ℝ)*(y 5) + (g 1)≤0:=by
    have A:=averaged_G_le_V M 1
    change g 1≤v 1 at A
    rw [v1] at A
    linarith only [A]
  have row43:(-1/2:ℝ)*(y 0) + (-13/30:ℝ)*(y 1) + (-11/30:ℝ)*(y 2) + (-3/10:ℝ)*(y 3) + (-7/30:ℝ)*(y 4) + (-1/6:ℝ)*(y 5) + (g 2)≤0:=by
    have A:=averaged_G_le_V M 2
    change g 2≤v 2 at A
    rw [v2] at A
    linarith only [A]
  have row44:(-1/6:ℝ)*(x 0) + (-1/6:ℝ)*(x 1) + (-1/6:ℝ)*(x 2) + (-1/6:ℝ)*(x 3) + (-1/6:ℝ)*(x 4) + (-1/6:ℝ)*(x 5) + (g 3)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 3 (by decide) (by simp)
    change g 3≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row46:(-1/6:ℝ)*(x 0) + (-1/6:ℝ)*(x 1) + (-1/6:ℝ)*(x 2) + (-1/6:ℝ)*(x 3) + (-1/6:ℝ)*(x 4) + (-1/6:ℝ)*(x 5) + (g 4)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 4 (by decide) (by simp)
    change g 4≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row48:(-1/6:ℝ)*(x 0) + (-1/6:ℝ)*(x 1) + (-1/6:ℝ)*(x 2) + (-1/6:ℝ)*(x 3) + (-1/6:ℝ)*(x 4) + (-1/6:ℝ)*(x 5) + (g 5)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 5 (by decide) (by simp)
    change g 5≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row50:(-1/6:ℝ)*(x 0) + (-1/6:ℝ)*(x 1) + (-1/6:ℝ)*(x 2) + (-1/6:ℝ)*(x 3) + (-1/6:ℝ)*(x 4) + (-1/6:ℝ)*(x 5) + (g 6)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 6 (by decide) (by simp)
    change g 6≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have cert:=avg_active_6_dual B (F B) (F 0) x y g row0 row2 row6 row9 row10 row14 row17 row22 row24 row29 row31 row36 row38 row41 row43 row44 row46 row48 row50
  have E:=averaged_E_sum M muB 6 (by simp)
  have D:=averaged_D_sum M hF muB bounds 6 (by simp)
  have eFull:subsetAvg (univ:Finset (Fin 6)) 6 (subsetE M)=subsetE M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 6)) (subsetE M)
  have dFull:subsetAvg (univ:Finset (Fin 6)) 6 (subsetD M)=subsetD M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 6)) (subsetD M)
  rw [eFull] at E
  rw [dFull] at D
  change subsetE M univ=∑ j∈range 6,v (j+1) at E
  change subsetD M univ=∑ j∈range 6,g (j+1) at D
  simp only [sum_range_succ,sum_range_zero,zero_add] at E D
  rw [v1,v2,v3,v4,v5,v6] at E
  unfold subsetE base at E
  unfold subsetD at D
  norm_num at E D
  linarith only [E,D,cert]

#print axioms avg_active_6_dual
#print axioms average_exact_active_6_sorted
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

theorem active_6_exact_bound (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)(card:S.card=6)
    (active:∀ i∈S,B≤F (c i)):
    34*M.RB S≤35*M.HB S:=by
  obtain ⟨v,hv,sort⟩:=descending_enumeration c 6 S card
  have vu:(univ:Finset (Fin 6)).map v⊆U:=by rw [hv]; exact hs
  let Q:=restrictRecurrences M v vu
  have vb:∀ i∈(univ:Finset (Fin 6)),((c∘v) i:ℝ)≤B:=by
    intro i hi
    apply bounds (v i);apply hs
    rw [←hv];exact mem_map.mpr ⟨i,hi,rfl⟩
  have va:∀ i:Fin 6, B≤F ((c∘v) i):=by
    intro i;apply active (v i);rw [←hv];exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have H:=average_exact_active_6_sorted Q hF muB vb va sort
  change 34*M.RB (univ.map v)≤35*M.HB (univ.map v) at H
  rwa [hv] at H

theorem active_6_pruned_bound (M:Recurrences F c B U)(hF:StageShape F)
    (B0:0≤B)(bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)
    (card:(activeSet F B c S).card=6):
    34*M.RB S≤35*M.HB S:=by
  rcases le_or_gt B (F 0) with h|h
  · have E:=high_mean_full_eq M hF h bounds S hs
    have H:=B0.trans (hb_ge M hF S hs)
    linarith only [E,H]
  · have R:=rb_eq_prune M hF S hs
    have H:=hb_ge_prune M hF bounds S hs
    have A:=active_6_exact_bound M hF h.le bounds (activeSet F B c S) ((active_subset S).trans hs) card
      (fun i hi=>(active_mem S i).mp hi |>.2)
    linarith only [R,H,A]

theorem actual_integrable_6_active {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x→(c i:ℝ)≤(c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let G:=oneRandomStages F c x
    (activeSet F B c U).card=6 → 34*revealedOrder G≤35*hiddenOrder G:=by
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
  have H:=active_6_pruned_bound Q shape (NNReal.coe_nonneg _) ub U Subset.rfl card
  change 34*revTest G id (insert b (insert x U))≤35*hidSet G (insert b (insert x U)) at H
  have E:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by
    ext i; simp [U];tauto
  rw [E] at H
  change 34*revealedOrder G≤35*hiddenOrder G
  simpa [revTest,hidSet,revealedOrder,hiddenOrder] using H

#print axioms active_6_exact_bound
#print axioms active_6_pruned_bound
#print axioms actual_integrable_6_active


end
end HeterogeneousSure
end OrderValue
