import MathProofs.DecisionDispatchNormalizedIID
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
def normalizedIIDMixed (n p j:ℕ):ℝ:=∑ x:Fin n→Bool,uniformFacts x*(normalizedFact x)^p*normalizedWalsh j x
theorem normalized_iid_mixed_walk (n:ℕ) (hn:0<n) (p j:ℕ):
    normalizedIIDMixed n p j=realBackwardWalk (n+1) (normalizedKrawWeight n) p j:=by
  induction p generalizing j with
  | zero=>
    unfold normalizedIIDMixed
    simp only [pow_zero,mul_one,realBackwardWalk]
    exact normalized_walsh_expect j
  | succ p ih=>
    by_cases jn:j≤n
    · rw [realBackwardWalk,if_pos (by omega : j<n+1)]
      unfold normalizedIIDMixed
      calc
        _=∑ x:Fin n→Bool,uniformFacts x*(normalizedFact x)^p*
            (normalizedWalsh (j+1) x+(if j=0 then 0 else normalizedKrawWeight n j*normalizedWalsh (j-1) x)):=by
          apply sum_congr rfl;intro x _
          rw [←normalized_walsh_recurrence hn j jn x,pow_succ]
          ring
        _= (if j=0 then 0 else normalizedKrawWeight n j*normalizedIIDMixed n p (j-1))+
            normalizedIIDMixed n p (j+1):=by
          by_cases z:j=0
          · simp [z,normalizedIIDMixed]
          · simp only [if_neg z,normalizedIIDMixed,mul_add,sum_add_distrib,mul_sum]
            rw [add_comm]
            congr 1
            apply sum_congr rfl;intro x _
            ring
        _=_:=by rw [ih,ih]
    · rw [realBackwardWalk,if_neg (by omega : ¬j<n+1)]
      unfold normalizedIIDMixed
      simp_rw [normalized_walsh_outside j _ (by omega : n<j),mul_zero,sum_const_zero]
theorem normalized_iid_return (n p:ℕ) (hn:0<n):
    (∑ x:Fin n→Bool,uniformFacts x*(normalizedFact x)^p)=
      realWeightedWalk (n+1) (normalizedKrawWeight n) p 0:=by
  rw [←real_backward_return,←normalized_iid_mixed_walk n hn]
  simp [normalizedIIDMixed,normalized_walsh_zero]
theorem normalized_iid_even_limit (s:ℕ):
    Tendsto (fun n:ℕ=>∑ x:Fin n→Bool,uniformFacts x*(normalizedFact x)^(2*s))
      atTop (𝓝 (hermiteWalk (s+1) (2*s) 0:ℝ)):=by
  apply (normalized_kraw_walk_limit (s+1) (2*s) 0).congr'
  filter_upwards [eventually_ge_atTop (max 1 s)] with n hn
  rw [normalized_iid_return n (2*s) (by omega)]
  exact (real_weighted_walk_cutoff (s+1) (n+1) (normalizedKrawWeight n) (2*s) 0 (by omega) (by omega) (by omega) (by omega)).symm
#print axioms normalized_iid_mixed_walk
#print axioms normalized_iid_return
#print axioms normalized_iid_even_limit
end
end DecisionDispatch
