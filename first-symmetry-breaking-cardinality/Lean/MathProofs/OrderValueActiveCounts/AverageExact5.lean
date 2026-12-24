import MathProofs.OrderValueActiveCounts.AverageActiveRecurrences
import MathProofs.OrderValueActiveCounts.SortedRecurrences
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0

/-- Rational finite-dimensional dual; abstract variables avoid
unfolding the stopping recurrences in the algebraic proof. -/
theorem avg_active_5_dual (B C μ:ℝ)(x y:Fin 5→ℝ)(g:ℕ→ℝ)
    (row0:-1*μ + (x 0) + (y 0)≤0)
    (row3:-1*C + 3*(x 0) + 2*(y 0)≤0)
    (row6:-1*(y 0) + (y 1)≤0)
    (row10:-1*C + 3*(x 1) + 2*(y 1)≤0)
    (row13:-1*(y 1) + (y 2)≤0)
    (row17:-1*C + 3*(x 2) + 2*(y 2)≤0)
    (row20:-1*(y 2) + (y 3)≤0)
    (row23:-1*B + 2*(x 3) + (y 3)≤0)
    (row24:-1*C + 3*(x 3) + 2*(y 3)≤0)
    (row29:-1*B + μ + (x 4)≤0)
    (row30:-1*B + 2*(x 4) + (y 4)≤0)
    (row34:(-1/5:ℝ)*(y 0) + (-1/5:ℝ)*(y 1) + (-1/5:ℝ)*(y 2) + (-1/5:ℝ)*(y 3) + (-1/5:ℝ)*(y 4) + (g 1)≤0)
    (row35:(-1/5:ℝ)*(x 0) + (-1/5:ℝ)*(x 1) + (-1/5:ℝ)*(x 2) + (-1/5:ℝ)*(x 3) + (-1/5:ℝ)*(x 4) + (g 2)≤0)
    (row36:(-3/5:ℝ)*(y 0) + (-1/2:ℝ)*(y 1) + (-2/5:ℝ)*(y 2) + (-3/10:ℝ)*(y 3) + (-1/5:ℝ)*(y 4) + (g 2)≤0)
    (row37:(-1/5:ℝ)*(x 0) + (-1/5:ℝ)*(x 1) + (-1/5:ℝ)*(x 2) + (-1/5:ℝ)*(x 3) + (-1/5:ℝ)*(x 4) + (g 3)≤0)
    (row39:(-1/5:ℝ)*(x 0) + (-1/5:ℝ)*(x 1) + (-1/5:ℝ)*(x 2) + (-1/5:ℝ)*(x 3) + (-1/5:ℝ)*(x 4) + (g 4)≤0)
    (row41:(-1/5:ℝ)*(x 0) + (-1/5:ℝ)*(x 1) + (-1/5:ℝ)*(x 2) + (-1/5:ℝ)*(x 3) + (-1/5:ℝ)*(x 4) + (g 5)≤0)
    : (-1/64:ℝ)*B + (-1/64:ℝ)*C + (-1/192:ℝ)*(y 0) + (-1/384:ℝ)*(y 1) + (-1/640:ℝ)*(y 2) + (-1/960:ℝ)*(y 3) + (-1/1344:ℝ)*(y 4) + (1/42:ℝ)*(g 1) + (1/42:ℝ)*(g 2) + (1/42:ℝ)*(g 3) + (1/42:ℝ)*(g 4) + (1/42:ℝ)*(g 5)≤0:=by
    linear_combination (1/1344:ℝ)*row0 + (5/1008:ℝ)*row3 + (17/20160:ℝ)*row6 + (1/192:ℝ)*row10 + (11/20160:ℝ)*row13 + (1/192:ℝ)*row17 + (37/40320:ℝ)*row20 + (5/672:ℝ)*row23 + (1/4032:ℝ)*row24 + (1/1344:ℝ)*row29 + (5/672:ℝ)*row30 + (1/42:ℝ)*row34 + (3/448:ℝ)*row35 + (23/1344:ℝ)*row36 + (1/42:ℝ)*row37 + (1/42:ℝ)*row39 + (1/42:ℝ)*row41

/-- Same sharp bound from subset-cardinality averages. -/
theorem average_exact_active_5_sorted {F:ℝ→ℝ}{c:Fin 5→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 5)),(c i:ℝ)≤B)
    (act:∀ i:Fin 5, B≤F (c i))(sorted:Antitone c):
    31*M.RB univ≤32*M.HB univ:=by
  let x:Fin 5→ℝ:=fun i=>deficit F B (c i)
  let y:Fin 5→ℝ:=fun i=>surplus F B (c i)
  let g:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetG M)
  let v:ℕ→ℝ:=fun r=>subsetAvg univ r (subsetV M)
  have v0:v 0=0:=by
    simp [v,subsetAvg_zero,subsetV_empty M muB]
  have enum:(univ:Finset (Fin 5))=({0,1,2,3,4}:Finset (Fin 5)):=by decide
  have w1:subsetAvg (univ:Finset (Fin 5)) 1 (fun T=>F (top c T)-B)=(1/5:ℝ)*(y 0) + (1/5:ℝ)*(y 1) + (1/5:ℝ)*(y 2) + (1/5:ℝ)*(y 3) + (1/5:ℝ)*(y 4):=by
    rw [averaged_rank_max c sorted F B 0]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 5)∉({1,2,3,4}:Finset (Fin 5))),Finset.sum_insert (by decide : (1:Fin 5)∉({2,3,4}:Finset (Fin 5))),Finset.sum_insert (by decide : (2:Fin 5)∉({3,4}:Finset (Fin 5))),Finset.sum_insert (by decide : (3:Fin 5)∉({4}:Finset (Fin 5))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v1:v 1=(1/5:ℝ)*(y 0) + (1/5:ℝ)*(y 1) + (1/5:ℝ)*(y 2) + (1/5:ℝ)*(y 3) + (1/5:ℝ)*(y 4):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 0 (by simp)
    change v 1=subsetAvg univ 1 (fun T=>F (top c T)-B)+v 0 at H
    linarith only [H,w1,v0]
  have w2:subsetAvg (univ:Finset (Fin 5)) 2 (fun T=>F (top c T)-B)=(2/5:ℝ)*(y 0) + (3/10:ℝ)*(y 1) + (1/5:ℝ)*(y 2) + (1/10:ℝ)*(y 3):=by
    rw [averaged_rank_max c sorted F B 1]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 5)∉({1,2,3,4}:Finset (Fin 5))),Finset.sum_insert (by decide : (1:Fin 5)∉({2,3,4}:Finset (Fin 5))),Finset.sum_insert (by decide : (2:Fin 5)∉({3,4}:Finset (Fin 5))),Finset.sum_insert (by decide : (3:Fin 5)∉({4}:Finset (Fin 5))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v2:v 2=(3/5:ℝ)*(y 0) + (1/2:ℝ)*(y 1) + (2/5:ℝ)*(y 2) + (3/10:ℝ)*(y 3) + (1/5:ℝ)*(y 4):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 1 (by simp)
    change v 2=subsetAvg univ 2 (fun T=>F (top c T)-B)+v 1 at H
    linarith only [H,w2,v1]
  have w3:subsetAvg (univ:Finset (Fin 5)) 3 (fun T=>F (top c T)-B)=(3/5:ℝ)*(y 0) + (3/10:ℝ)*(y 1) + (1/10:ℝ)*(y 2):=by
    rw [averaged_rank_max c sorted F B 2]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 5)∉({1,2,3,4}:Finset (Fin 5))),Finset.sum_insert (by decide : (1:Fin 5)∉({2,3,4}:Finset (Fin 5))),Finset.sum_insert (by decide : (2:Fin 5)∉({3,4}:Finset (Fin 5))),Finset.sum_insert (by decide : (3:Fin 5)∉({4}:Finset (Fin 5))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v3:v 3=(6/5:ℝ)*(y 0) + (4/5:ℝ)*(y 1) + (1/2:ℝ)*(y 2) + (3/10:ℝ)*(y 3) + (1/5:ℝ)*(y 4):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 2 (by simp)
    change v 3=subsetAvg univ 3 (fun T=>F (top c T)-B)+v 2 at H
    linarith only [H,w3,v2]
  have w4:subsetAvg (univ:Finset (Fin 5)) 4 (fun T=>F (top c T)-B)=(4/5:ℝ)*(y 0) + (1/5:ℝ)*(y 1):=by
    rw [averaged_rank_max c sorted F B 3]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 5)∉({1,2,3,4}:Finset (Fin 5))),Finset.sum_insert (by decide : (1:Fin 5)∉({2,3,4}:Finset (Fin 5))),Finset.sum_insert (by decide : (2:Fin 5)∉({3,4}:Finset (Fin 5))),Finset.sum_insert (by decide : (3:Fin 5)∉({4}:Finset (Fin 5))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v4:v 4=2*(y 0) + (y 1) + (1/2:ℝ)*(y 2) + (3/10:ℝ)*(y 3) + (1/5:ℝ)*(y 4):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 3 (by simp)
    change v 4=subsetAvg univ 4 (fun T=>F (top c T)-B)+v 3 at H
    linarith only [H,w4,v3]
  have w5:subsetAvg (univ:Finset (Fin 5)) 5 (fun T=>F (top c T)-B)=(y 0):=by
    rw [averaged_rank_max c sorted F B 4]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 5)∉({1,2,3,4}:Finset (Fin 5))),Finset.sum_insert (by decide : (1:Fin 5)∉({2,3,4}:Finset (Fin 5))),Finset.sum_insert (by decide : (2:Fin 5)∉({3,4}:Finset (Fin 5))),Finset.sum_insert (by decide : (3:Fin 5)∉({4}:Finset (Fin 5))),Finset.sum_singleton]
    norm_num [y, Nat.choose] <;> ring
  have v5:v 5=3*(y 0) + (y 1) + (1/2:ℝ)*(y 2) + (3/10:ℝ)*(y 3) + (1/5:ℝ)*(y 4):=by
    have H:=averaged_V_step M hF (fun i _=>act i) 4 (by simp)
    change v 5=subsetAvg univ 5 (fun T=>F (top c T)-B)+v 4 at H
    linarith only [H,w5,v4]
  have row0:-1*(F 0) + (x 0) + (y 0)≤0:=by
    dsimp [x,y]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c 0))]
  have row3:-1*(F B) + 3*(x 0) + 2*(y 0)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 0)) (bounds 0 (mem_univ _)) muB (act 0)).2.2.2]
  have row6:-1*(y 0) + (y 1)≤0:=by
    have Q:(c 1:ℝ)≤c 0:=by exact_mod_cast sorted (by decide : (0:Fin 5)≤1)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row10:-1*(F B) + 3*(x 1) + 2*(y 1)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 1)) (bounds 1 (mem_univ _)) muB (act 1)).2.2.2]
  have row13:-1*(y 1) + (y 2)≤0:=by
    have Q:(c 2:ℝ)≤c 1:=by exact_mod_cast sorted (by decide : (1:Fin 5)≤2)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row17:-1*(F B) + 3*(x 2) + 2*(y 2)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 2)) (bounds 2 (mem_univ _)) muB (act 2)).2.2.2]
  have row20:-1*(y 2) + (y 3)≤0:=by
    have Q:(c 3:ℝ)≤c 2:=by exact_mod_cast sorted (by decide : (2:Fin 5)≤3)
    dsimp [y,surplus]
    linarith only [hF.mono Q]
  have row23:-1*B + 2*(x 3) + (y 3)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 3)) (bounds 3 (mem_univ _)) muB (act 3)).2.2.1]
  have row24:-1*(F B) + 3*(x 3) + 2*(y 3)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 3)) (bounds 3 (mem_univ _)) muB (act 3)).2.2.2]
  have row29:-1*B + (F 0) + (x 4)≤0:=by
    dsimp [x,y]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c 4:ℝ)]
  have row30:-1*B + 2*(x 4) + (y 4)≤0:=by
    dsimp [x,y]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c 4)) (bounds 4 (mem_univ _)) muB (act 4)).2.2.1]
  have avgX:xAvg F B c univ=(1/5:ℝ)*(x 0) + (1/5:ℝ)*(x 1) + (1/5:ℝ)*(x 2) + (1/5:ℝ)*(x 3) + (1/5:ℝ)*(x 4):=by
    unfold xAvg average
    simp only [card_univ,Fintype.card_fin]
    rw [enum,Finset.sum_insert (by decide : (0:Fin 5)∉({1,2,3,4}:Finset (Fin 5))),Finset.sum_insert (by decide : (1:Fin 5)∉({2,3,4}:Finset (Fin 5))),Finset.sum_insert (by decide : (2:Fin 5)∉({3,4}:Finset (Fin 5))),Finset.sum_insert (by decide : (3:Fin 5)∉({4}:Finset (Fin 5))),Finset.sum_singleton]
    norm_num [x] <;> ring
  have row34:(-1/5:ℝ)*(y 0) + (-1/5:ℝ)*(y 1) + (-1/5:ℝ)*(y 2) + (-1/5:ℝ)*(y 3) + (-1/5:ℝ)*(y 4) + (g 1)≤0:=by
    have A:=averaged_G_le_V M 1
    change g 1≤v 1 at A
    rw [v1] at A
    linarith only [A]
  have row35:(-1/5:ℝ)*(x 0) + (-1/5:ℝ)*(x 1) + (-1/5:ℝ)*(x 2) + (-1/5:ℝ)*(x 3) + (-1/5:ℝ)*(x 4) + (g 2)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 2 (by decide) (by simp)
    change g 2≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row36:(-3/5:ℝ)*(y 0) + (-1/2:ℝ)*(y 1) + (-2/5:ℝ)*(y 2) + (-3/10:ℝ)*(y 3) + (-1/5:ℝ)*(y 4) + (g 2)≤0:=by
    have A:=averaged_G_le_V M 2
    change g 2≤v 2 at A
    rw [v2] at A
    linarith only [A]
  have row37:(-1/5:ℝ)*(x 0) + (-1/5:ℝ)*(x 1) + (-1/5:ℝ)*(x 2) + (-1/5:ℝ)*(x 3) + (-1/5:ℝ)*(x 4) + (g 3)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 3 (by decide) (by simp)
    change g 3≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row39:(-1/5:ℝ)*(x 0) + (-1/5:ℝ)*(x 1) + (-1/5:ℝ)*(x 2) + (-1/5:ℝ)*(x 3) + (-1/5:ℝ)*(x 4) + (g 4)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 4 (by decide) (by simp)
    change g 4≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have row41:(-1/5:ℝ)*(x 0) + (-1/5:ℝ)*(x 1) + (-1/5:ℝ)*(x 2) + (-1/5:ℝ)*(x 3) + (-1/5:ℝ)*(x 4) + (g 5)≤0:=by
    have A:=averaged_G_le_x M hF muB (fun i _=>act i) 5 (by decide) (by simp)
    change g 5≤xAvg F B c univ at A
    rw [avgX] at A
    linarith only [A]
  have cert:=avg_active_5_dual B (F B) (F 0) x y g row0 row3 row6 row10 row13 row17 row20 row23 row24 row29 row30 row34 row35 row36 row37 row39 row41
  have E:=averaged_E_sum M muB 5 (by simp)
  have D:=averaged_D_sum M hF muB bounds 5 (by simp)
  have eFull:subsetAvg (univ:Finset (Fin 5)) 5 (subsetE M)=subsetE M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 5)) (subsetE M)
  have dFull:subsetAvg (univ:Finset (Fin 5)) 5 (subsetD M)=subsetD M univ:=by
    simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin 5)) (subsetD M)
  rw [eFull] at E
  rw [dFull] at D
  change subsetE M univ=∑ j∈range 5,v (j+1) at E
  change subsetD M univ=∑ j∈range 5,g (j+1) at D
  simp only [sum_range_succ,sum_range_zero,zero_add] at E D
  rw [v1,v2,v3,v4,v5] at E
  unfold subsetE base at E
  unfold subsetD at D
  norm_num at E D
  linarith only [E,D,cert]

#print axioms avg_active_5_dual
#print axioms average_exact_active_5_sorted
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

theorem active_5_exact_bound (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)(card:S.card=5)
    (active:∀ i∈S,B≤F (c i)):
    31*M.RB S≤32*M.HB S:=by
  obtain ⟨v,hv,sort⟩:=descending_enumeration c 5 S card
  have vu:(univ:Finset (Fin 5)).map v⊆U:=by rw [hv]; exact hs
  let Q:=restrictRecurrences M v vu
  have vb:∀ i∈(univ:Finset (Fin 5)),((c∘v) i:ℝ)≤B:=by
    intro i hi
    apply bounds (v i);apply hs
    rw [←hv];exact mem_map.mpr ⟨i,hi,rfl⟩
  have va:∀ i:Fin 5, B≤F ((c∘v) i):=by
    intro i;apply active (v i);rw [←hv];exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have H:=average_exact_active_5_sorted Q hF muB vb va sort
  change 31*M.RB (univ.map v)≤32*M.HB (univ.map v) at H
  rwa [hv] at H

theorem active_5_pruned_bound (M:Recurrences F c B U)(hF:StageShape F)
    (B0:0≤B)(bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)
    (card:(activeSet F B c S).card=5):
    31*M.RB S≤32*M.HB S:=by
  rcases le_or_gt B (F 0) with h|h
  · have E:=high_mean_full_eq M hF h bounds S hs
    have H:=B0.trans (hb_ge M hF S hs)
    linarith only [E,H]
  · have R:=rb_eq_prune M hF S hs
    have H:=hb_ge_prune M hF bounds S hs
    have A:=active_5_exact_bound M hF h.le bounds (activeSet F B c S) ((active_subset S).trans hs) card
      (fun i hi=>(active_mem S i).mp hi |>.2)
    linarith only [R,H,A]

theorem actual_integrable_5_active {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x→(c i:ℝ)≤(c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let G:=oneRandomStages F c x
    (activeSet F B c U).card=5 → 31*revealedOrder G≤32*hiddenOrder G:=by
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
  have H:=active_5_pruned_bound Q shape (NNReal.coe_nonneg _) ub U Subset.rfl card
  change 31*revTest G id (insert b (insert x U))≤32*hidSet G (insert b (insert x U)) at H
  have E:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by
    ext i; simp [U];tauto
  rw [E] at H
  change 31*revealedOrder G≤32*hiddenOrder G
  simpa [revTest,hidSet,revealedOrder,hiddenOrder] using H

#print axioms active_5_exact_bound
#print axioms active_5_pruned_bound
#print axioms actual_integrable_5_active


end
end HeterogeneousSure
end OrderValue
