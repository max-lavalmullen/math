import MathProofs.DecisionDispatchFeedbackExpectation
import MathProofs.DecisionDispatchFeedbackBaseline
namespace DecisionDispatch
open Filter Finset Topology
noncomputable section
theorem limiting_feedback_power_majorant (q:ℝ) (hq:0<q) (h1:q<1) (s:ℕ):
    ∀ θ:ℝ,0≤θ→θ≤1→limitingFeedbackPayoff q θ≤(1/(q/4)^(2*s))*θ^(2*s):=by
  intro θ h0 ht
  by_cases h:θ<q/4
  · rw [limiting_feedback_zero q hq h1 θ h]
    positivity
  · have T:0<q/4:=by positivity
    have U:limitingFeedbackPayoff q θ≤1:=by
      unfold limitingFeedbackPayoff
      have B:(1-q)*θ≤1-q:=by nlinarith [mul_le_mul_of_nonneg_left ht (show 0≤1-q by linarith)]
      have C:max ((1-q)*θ-q) 0≤1:=max_le (by linarith) (by norm_num)
      exact (mul_le_mul_of_nonneg_left C (by linarith)).trans (by linarith)
    apply U.trans
    rw [div_mul_eq_mul_div,one_mul]
    apply (le_div_iff₀ (by positivity : 0<(q/4)^(2*s))).mpr
    rw [one_mul]
    exact pow_le_pow_left₀ T.le (le_of_not_gt h) _
theorem finite_feedback_nonnegative (q:ℝ) (n:ℕ) (θ:ℝ) (hθ:θ≤1):
    0≤finiteFeedbackPayoff q n θ:=mul_nonneg (sub_nonneg.mpr hθ) (le_max_right _ _)
theorem iid_feedback_excess_scaled_zero (s:ℕ) (q:ℝ) (hq:0<q) (h1:q<1):
    Tendsto (fun n:ℕ=>(n:ℝ)^s*(∑ x:Fin n→Bool,uniformFacts x*
      finiteFeedbackPayoff q n (factMagnitude x/(n:ℝ)))) atTop (𝓝 0):=by
  let C:ℝ:=1/(q/4)^(2*(s+1))
  let B:ℝ:=C*((s+1).factorial:ℝ)+2
  have L:=tail_region_eventual_upper (s+1) (2*(s+1)) le_rfl (limitingFeedbackPayoff q) (q/4) C 1
    (by positivity) (by unfold C;positivity) (by norm_num)
    (fun t ht=>(limiting_feedback_zero q hq h1 t ht).le) (limiting_feedback_power_majorant q hq h1 (s+1))
  have A:=feedback_expectation_transfer q hq h1 (s+1) (2*(s+1)) le_rfl 1 (by norm_num)
  have U:=nat_real_inv_zero.const_mul B
  simp only [mul_zero] at U
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) U
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have N:0<(n:ℝ):=by positivity
    apply mul_nonneg (by positivity)
    exact sum_nonneg fun x _=>mul_nonneg (by unfold uniformFacts;positivity)
      (finite_feedback_nonnegative q n _ ((div_le_iff₀ N).mpr (by simpa using (fact_magnitude_bounds x).2)))
  · filter_upwards [L,A,eventually_gt_atTop (0:ℕ)] with n l a hn
    have N:0<(n:ℝ):=by positivity
    have mn:∀ x:Fin n→Bool,0≤uniformFacts x:=by intro;unfold uniformFacts;positivity
    have M:=iid_all_marginals (2*(s+1)) (Fin n)
    have H:=l (Fin n→Bool) uniformFacts (fun x i=>x i) mn uniform_facts_sum M
    have W:=a (Fin n→Bool) uniformFacts (fun x i=>x i) mn uniform_facts_sum M
    have Q:=le_abs_self ((n:ℝ)^(s+1)*((∑ x:Fin n→Bool,uniformFacts x*finiteFeedbackPayoff q n (factMagnitude x/(n:ℝ)))-
      ∑ x:Fin n→Bool,uniformFacts x*limitingFeedbackPayoff q (factMagnitude x/(n:ℝ))))
    have E:(n:ℝ)^(s+1)*(∑ x:Fin n→Bool,uniformFacts x*finiteFeedbackPayoff q n (factMagnitude x/(n:ℝ)))≤B:=by
      unfold B
      linarith
    calc
      _=( (n:ℝ)^(s+1)*(∑ x:Fin n→Bool,uniformFacts x*finiteFeedbackPayoff q n (factMagnitude x/(n:ℝ))))/(n:ℝ):=by rw [pow_succ];field_simp;ring
      _≤B/(n:ℝ):=div_le_div_of_nonneg_right E N.le
      _=_:=by ring
theorem general_robust_deficit_zero (s:ℕ) (q:ℝ) (hq:0<q) (h1:q<1):
    Tendsto (fun n:ℕ=>(n:ℝ)^s*(fourthRobustValue q n-(1+q)/2)) atTop (𝓝 0):=by
  have V:=(iid_feedback_excess_scaled_zero s q hq h1).div_const 2
  simp only [zero_div] at V
  apply V.congr'
  filter_upwards [feedback_mass_eventual q hq h1,eventually_gt_atTop (0:ℕ)] with n ch hn
  have M:∑ x:Fin n→Bool,uniformFacts x*(factMagnitude x)^2=n:=by simpa [iidMagnitudeMoment] using (iid_magnitude_second (J:=Fin n))
  have H:=finite_feedback_baseline q n hn ch.1.le ch.2.1.le ch.2.2 uniformFacts (fun x i=>x i) uniform_facts_sum M
  change iidSlice (J:=Fin n) (feedbackR q n) (feedbackD q n)=_ at H
  rw [fourthRobustValue,H]
  ring
#print axioms limiting_feedback_power_majorant
#print axioms finite_feedback_nonnegative
#print axioms iid_feedback_excess_scaled_zero
#print axioms general_robust_deficit_zero
end
end DecisionDispatch
