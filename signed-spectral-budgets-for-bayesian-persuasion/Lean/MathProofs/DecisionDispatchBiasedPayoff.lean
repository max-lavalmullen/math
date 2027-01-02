import MathProofs.DecisionDispatchSignedSpanning
import MathProofs.DecisionDispatchBiasedGrid
import MathProofs.DecisionDispatchBiasedTailCancellation
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {I K:Type} [Fintype I] [Fintype K]
theorem biased_center_macro_zero (p z:ℝ) (hp:0<p) (hp1:p<1):
    Tendsto (fun n:ℕ=>biasedGridNode p n (Real.sqrt (n:ℝ)*z)/(n:ℝ)) atTop (𝓝 0):=by
  have T:=(biased_central_normalized_limit p z hp hp1).mul inv_sqrt_nat_zero
  rw [mul_zero] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have N:0<(n:ℝ):=by exact_mod_cast hn
  have R:0<Real.sqrt (n:ℝ):=Real.sqrt_pos.mpr N
  change biasedGridNode p n (Real.sqrt (n:ℝ)*z)/Real.sqrt (n:ℝ)*
      (1/Real.sqrt (n:ℝ))=_
  rw [div_mul_div_comm, mul_one,←pow_two,Real.sq_sqrt N.le]
/-- Once the central nodes lie in the zero-payoff neighborhood, their
weights need not be bounded to prove the macroscopic payoff limit. -/
theorem biased_grid_payoff_limit (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ)
    (z:K→ℝ) (a:ℕ→K→ℝ) (w t:I→ℝ)
    (hl:∀ i,-p≤t i) (hu:∀ i,t i≤1-p)
    (f:ℝ→ℝ) (hf:Continuous f) (c:ℝ) (hc:0<c) (zero:∀ u,|u|<c→f u=0):
    Tendsto (fun n:ℕ=>(n:ℝ)^s*((∑ i:K,a n i*
      f (biasedGridNode p n (Real.sqrt (n:ℝ)*z i)/(n:ℝ)))+
      ∑ i:I,w i/(n:ℝ)^s*f (biasedMacroNode p (t i) n))) atTop
        (𝓝 (∑ i:I,w i*f (t i))):=by
  have E:∀ᶠ n:ℕ in atTop,∀ i:K,|biasedGridNode p n (Real.sqrt (n:ℝ)*z i)/(n:ℝ)|<c:=
    Filter.eventually_all.mpr (fun i=>by
      have T:=(biased_center_macro_zero p (z i) hp hp1).abs
      rw [abs_zero] at T
      exact T.eventually_lt tendsto_const_nhds hc)
  have T:Tendsto (fun n:ℕ=>∑ i:I,w i*f (biasedMacroNode p (t i) n)) atTop
      (𝓝 (∑ i:I,w i*f (t i))):=
    tendsto_finset_sum univ (fun i _=>
      ((hf.continuousAt.tendsto.comp (biased_macro_normalized_limit p (t i) (hl i) (hu i))).const_mul (w i)))
  apply T.congr'
  filter_upwards [E,eventually_gt_atTop (0:ℕ)] with n H hn
  have N:0<(n:ℝ):=by exact_mod_cast hn
  have Z:(∑ i:K,a n i*f (biasedGridNode p n (Real.sqrt (n:ℝ)*z i)/(n:ℝ)))=0:=by
    apply sum_eq_zero;intro i _;rw [zero _ (H i),mul_zero]
  rw [Z,zero_add,mul_sum]
  apply sum_congr rfl;intro i _
  field_simp [N.ne']
#print axioms biased_center_macro_zero
#print axioms biased_grid_payoff_limit
end
end DecisionDispatch
