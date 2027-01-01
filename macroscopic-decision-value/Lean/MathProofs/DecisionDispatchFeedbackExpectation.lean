import MathProofs.DecisionDispatchFeedbackApprox
namespace DecisionDispatch
open Filter Finset Topology
noncomputable section
/-- Uniform transfer from all fixed localized payoff limits to the
dimension-dependent feedback score, at the sharp n^s scale. -/
theorem feedback_expectation_transfer (q:ℝ) (hq:0<q) (h1:q<1)
    (s k:ℕ) (hk:2*s≤k) (ε:ℝ) (he:0<ε):
    ∀ᶠ n:ℕ in atTop,∀ (Ω:Type) [Fintype Ω] (μ:Ω→ℝ) (F:Ω→Fin n→Bool)
      (mn:∀ i,0≤μ i) (ms:∑ i,μ i=1) (M:marginalUniform μ F k),
      |(n:ℝ)^s*((∑ i,μ i*finiteFeedbackPayoff q n (factMagnitude (F i)/(n:ℝ)))-
        ∑ i,μ i*limitingFeedbackPayoff q (factMagnitude (F i)/(n:ℝ)))|≤ε:=by
  let c:=q/4
  let g(θ:ℝ):ℝ:=if θ<c then 0 else θ^(2*s)
  let B:ℝ:=s.factorial+1
  have Bp:0<B:=by unfold B;positivity
  have P:=feedback_payoff_weighted_approx q hq h1 s (ε/B) (by positivity)
  have U:=tail_region_eventual_upper s k hk g c 1 1 (by unfold c;positivity) (by norm_num) (by norm_num)
    (fun θ h=>by simp [g, h]) (fun θ h0 h2=>by unfold g;split_ifs <;> simp [pow_nonneg h0])
  filter_upwards [P,U,eventually_gt_atTop (0:ℕ)] with n p u hn
  intro Ω _ μ F mn ms M
  let θ(i:Ω):ℝ:=factMagnitude (F i)/(n:ℝ)
  have N:0<(n:ℝ):=by positivity
  have t0(i:Ω):0≤θ i:=div_nonneg (fact_magnitude_bounds (F i)).1 N.le
  have t1(i:Ω):θ i≤1:=(div_le_iff₀ N).mpr (by simpa using (fact_magnitude_bounds (F i)).2)
  have H:=u Ω μ F mn ms M
  simp only [one_mul] at H
  change (n:ℝ)^s*(∑ i,μ i*g (θ i))≤B at H
  have E(i:Ω):|finiteFeedbackPayoff q n (θ i)-limitingFeedbackPayoff q (θ i)|≤(ε/B)*g (θ i):=
    p _ (t0 i) (t1 i)
  have P1:|(∑ i,μ i*finiteFeedbackPayoff q n (θ i))-(∑ i,μ i*limitingFeedbackPayoff q (θ i))|≤
      (ε/B)*∑ i,μ i*g (θ i):=by
    rw [←sum_sub_distrib]
    simp_rw [←mul_sub]
    calc
      _≤∑ i,|μ i*(finiteFeedbackPayoff q n (θ i)-limitingFeedbackPayoff q (θ i))|:=abs_sum_le_sum_abs _ _
      _≤∑ i,μ i*((ε/B)*g (θ i)):=sum_le_sum fun i _=>by rw [abs_mul,abs_of_nonneg (mn i)];exact mul_le_mul_of_nonneg_left (E i) (mn i)
      _=_:=by simp_rw [show ∀ i:Ω,μ i*((ε/B)*g (θ i))=(ε/B)*(μ i*g (θ i)) by intro;ring,←mul_sum]
  rw [abs_mul,abs_of_nonneg (pow_nonneg N.le _)]
  calc
    _≤(n:ℝ)^s*((ε/B)*∑ i,μ i*g (θ i)):=mul_le_mul_of_nonneg_left P1 (by positivity)
    _=(ε/B)*((n:ℝ)^s*∑ i,μ i*g (θ i)):=by ring
    _≤(ε/B)*B:=mul_le_mul_of_nonneg_left H (by positivity)
    _=ε:=div_mul_cancel₀ _ Bp.ne'
theorem iid_all_marginals (k:ℕ) (J:Type) [Fintype J] [DecidableEq J]:
    marginalUniform (uniformFacts (J:=J)) (fun x i=>x i) k:=by
  apply moments_imply_marginals _ _ _ uniform_facts_sum
  intro S hS hk
  exact walsh_uniform_zero S hS
#print axioms feedback_expectation_transfer
#print axioms iid_all_marginals
end
end DecisionDispatch
