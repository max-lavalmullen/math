import MathProofs.DecisionDispatchHermiteWalk
import MathProofs.DecisionDispatchGridLimits
namespace DecisionDispatch
open Filter Topology
noncomputable section
/-- Arbitrary real down-step weights, with unit up-steps.
Retains finite-dimensionality for varying recurrence coefficients. -/
def realWeightedWalk (cap:ℕ) (d:ℕ→ℝ):ℕ→ℕ→ℝ
  | 0,j => if j=0 then 1 else 0
  | p+1,j => if j<cap then (if j=0 then 0 else realWeightedWalk cap d p (j-1))+
      d (j+1)*realWeightedWalk cap d p (j+1) else 0
theorem real_weighted_walk_limit (cap:ℕ) (d:ℕ→ℕ→ℝ) (b:ℕ→ℝ)
    (h:∀ j,Tendsto (fun n=>d n j) atTop (𝓝 (b j))) (p j:ℕ):
    Tendsto (fun n=>realWeightedWalk cap (d n) p j) atTop (𝓝 (realWeightedWalk cap b p j)):=by
  induction p generalizing j with
  | zero=>simp [realWeightedWalk,tendsto_const_nhds]
  | succ p ih=>
    by_cases hc:j<cap
    · by_cases hz:j=0
      · simp only [realWeightedWalk,if_pos hc,if_pos hz,zero_add]
        exact (h (j+1)).mul (ih (j+1))
      · simp only [realWeightedWalk,if_pos hc,if_neg hz]
        exact (ih (j-1)).add ((h (j+1)).mul (ih (j+1)))
    · simp [realWeightedWalk,hc,tendsto_const_nhds]
theorem real_weighted_hermite (cap p j:ℕ):
    realWeightedWalk cap (fun i=>(i:ℝ)) p j=(hermiteWalk cap p j:ℝ):=by
  induction p generalizing j with
  | zero=>simp [realWeightedWalk,hermiteWalk] <;> split_ifs <;> norm_num
  | succ p ih=>
    rw [realWeightedWalk,hermiteWalk]
    push_cast
    by_cases h:j<cap
    · rw [if_pos h,if_pos h,ih,ih] <;> split_ifs <;> norm_num
    · rw [if_neg h,if_neg h]
/-- For the normalized Krawtchouk recurrence, the down-step weight at
level j tends to the corresponding Hermite coefficient j. -/
def normalizedKrawWeight (n j:ℕ):ℝ:=(j:ℝ)*(1-((j:ℝ)-1)/(n:ℝ))
theorem normalized_kraw_weight_limit (j:ℕ):
    Tendsto (fun n:ℕ=>normalizedKrawWeight n j) atTop (𝓝 (j:ℝ)):=by
  have T:=nat_real_inv_zero.const_mul ((j:ℝ)-1)
  have Q:= (tendsto_const_nhds (x:=(1:ℝ))).sub T
  have H:=Q.const_mul (j:ℝ)
  simp only [mul_zero,sub_zero,mul_one] at H
  apply H.congr
  intro n
  change (j:ℝ)*(1-((j:ℝ)-1)*(1/(n:ℝ)))=_
  unfold normalizedKrawWeight
  ring
/-- Exact coefficient convergence of every fixed truncated path moment.
No analytic limit of eigenvalues is needed. -/
theorem normalized_kraw_walk_limit (cap p j:ℕ):
    Tendsto (fun n:ℕ=>realWeightedWalk cap (normalizedKrawWeight n) p j)
      atTop (𝓝 (hermiteWalk cap p j:ℝ)):=by
  rw [←real_weighted_hermite]
  exact real_weighted_walk_limit cap normalizedKrawWeight (fun i=>(i:ℝ)) normalized_kraw_weight_limit p j
#print axioms real_weighted_walk_limit
#print axioms real_weighted_hermite
#print axioms normalized_kraw_weight_limit
#print axioms normalized_kraw_walk_limit
end
end DecisionDispatch
