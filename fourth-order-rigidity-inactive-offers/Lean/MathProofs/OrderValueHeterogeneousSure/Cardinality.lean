import MathProofs.OrderValueHeterogeneousSure.Main
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
variable {α:Type*}[DecidableEq α]
variable {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

/-- Cardinality-dependent loss bound, sharp to first asymptotic order
when the number of active lower sure offers tends to infinity. -/
theorem active_cardinality_bound (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U)(hne:S.Nonempty)
    (active:∀ i∈S,B≤F (c i)):
    5*((S.card:ℝ)+1)*((S.card:ℝ)+2)*(M.RB S-M.HB S)≤2*(S.card:ℝ)*M.RB S:=by
  obtain ⟨xn,yn,L,K⟩:=active_average_bounds hF muB bounds S hs hne active
  have H:=active_full_gap M hF muB bounds S hs hne active
  have R:=active_full_R_lower M hF muB S hs active
  let N:ℝ:=((S.card:ℝ)+1)*((S.card:ℝ)+2)
  have Np:0<N:=by dsimp [N];positivity
  have r0:0≤(S.card:ℝ):=by positivity
  change N*(M.RB S-M.HB S)≤_ at H
  change (S.card:ℝ)*yAvg F B c S≤N*(M.RB S-base F B) at R
  have X:5*xAvg F B c S≤2*base F B:=by unfold base;linarith only [L,K,yn]
  have C:base F B≤M.RB S:=by
    by_contra! h
    have P:=mul_lt_mul_of_pos_left h Np
    nlinarith only [R,P,mul_nonneg r0 yn]
  have D:=mul_le_mul_of_nonneg_left (show 5*xAvg F B c S≤2*M.RB S by linarith only [X,C]) r0
  have E:=min_le_left (xAvg F B c S) (yAvg F B c S)
  have K:5*N*(M.RB S-M.HB S)≤2*(S.card:ℝ)*M.RB S:=by
    nlinarith only [D,H,E]
  dsimp [N] at K
  nlinarith only [K]

theorem cardinality_pruned_bound (M:Recurrences F c B U)(hF:StageShape F)
    (B0:0≤B)(bounds:∀ i∈U,(c i:ℝ)≤B)(S:Finset α)(hs:S⊆U):
    let m:ℝ:=(activeSet F B c S).card
    5*(m+1)*(m+2)*(M.RB S-M.HB S)≤2*m*M.RB S:=by
  dsimp only
  let P:=activeSet F B c S
  let m:ℝ:=P.card
  have m0:0≤m:=by dsimp [m];positivity
  have N0:0≤5*(m+1)*(m+2):=by positivity
  change 5*(m+1)*(m+2)*(M.RB S-M.HB S)≤2*m*M.RB S
  rcases le_or_gt B (F 0) with h|h
  · have E:=high_mean_full_eq M hF h bounds S hs
    have R0:=B0.trans (hb_ge M hF S hs)
    rw [E,sub_self,mul_zero]
    positivity
  · have R:=rb_eq_prune M hF S hs
    have H:=hb_ge_prune M hF bounds S hs
    change M.RB S=M.RB P at R
    change M.HB P≤M.HB S at H
    by_cases pe:P=∅
    · have he:M.RB S≤M.HB S:=by
        rw [pe,rb_empty M h.le] at R
        rw [pe,hb_empty M h.le] at H
        linarith
      have P0:m=0:=by simp [m,pe]
      rw [P0];simp
      linarith only [he]
    · have ha:∀ i∈P,B≤F (c i):=fun i hi=>(active_mem S i).mp hi |>.2
      have A:=active_cardinality_bound M hF h.le bounds P ((active_subset S).trans hs)
        (nonempty_iff_ne_empty.mpr pe) ha
      change 5*(m+1)*(m+2)*(M.RB P-M.HB P)≤2*m*M.RB P at A
      rw [R]
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_left H (M.RB P)) N0).trans A

/-- The active cardinality, rather than total label count, controls
the uniform loss for the actual arbitrary-integrable-law stopping games. -/
theorem actual_integrable_cardinality {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x→(c i:ℝ)≤(c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let m:ℝ:=(activeSet F B c U).card
    let G:=oneRandomStages F c x
    5*(m+1)*(m+2)*(revealedOrder G-hiddenOrder G)≤2*m*revealedOrder G:=by
  dsimp only
  let F:=integralStage P X
  let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
  let m:ℝ:=(activeSet F (c b:ℝ) c U).card
  let G:=oneRandomStages F c x
  have shape:=integrable_stage_shape P X hx ix px
  have xu:x∉U:=by simp [U]
  have bu:b∉U:=by simp [U]
  have ub:∀ i∈U,(c i:ℝ)≤(c b:ℝ):=by
    intro i hi
    exact bounds i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
  let Q:=actualRecurrences F shape c x b bx U xu bu ub
  have H:=cardinality_pruned_bound Q shape (NNReal.coe_nonneg _) ub U Subset.rfl
  change 5*(m+1)*(m+2)*(revTest G id (insert b (insert x U))-hidSet G (insert b (insert x U)))≤
    2*m*revTest G id (insert b (insert x U)) at H
  have E:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by
    ext i;simp [U];tauto
  rw [E] at H
  change 5*(m+1)*(m+2)*(revealedOrder G-hiddenOrder G)≤2*m*revealedOrder G
  simpa [revTest,hidSet,revealedOrder,hiddenOrder] using H

#print axioms actual_integrable_cardinality
#print axioms active_cardinality_bound
#print axioms cardinality_pruned_bound
end
end HeterogeneousSure
end OrderValue
