import MathProofs.DecisionDispatchWeightedWalkLimit
namespace DecisionDispatch
open Finset
noncomputable section
theorem real_weighted_walk_above (cap:ℕ) (d:ℕ→ℝ) (p j:ℕ) (h:p<j):
    realWeightedWalk cap d p j=0:=by
  induction p generalizing j with
  | zero=>simp [realWeightedWalk,show j≠0 by omega]
  | succ p ih=>
    rw [realWeightedWalk]
    split_ifs with h1 h2
    · omega
    · rw [ih (j-1) (by omega),ih (j+1) (by omega)];ring
    · rfl
theorem real_weighted_walk_outside (cap:ℕ) (d:ℕ→ℝ) (p j:ℕ)
    (hc:0<cap) (h:cap≤j):realWeightedWalk cap d p j=0:=by
  cases p with
  | zero=>simp [realWeightedWalk,show j≠0 by omega]
  | succ p=>simp [realWeightedWalk,show ¬ j<cap by omega]
/-- Exact joint cutoff: deleting arbitrary high levels cannot change a
return moment until a path can reach the first deleted level and return. -/
theorem real_weighted_walk_cutoff (m M:ℕ) (d:ℕ→ℝ) (p j:ℕ)
    (hm:0<m) (hM:m≤M) (hj:j≤m) (h:p+j<2*m):
    realWeightedWalk M d p j=realWeightedWalk m d p j:=by
  induction p generalizing j with
  | zero=>simp [realWeightedWalk]
  | succ p ih=>
    by_cases hjm:j=m
    · subst j
      rw [real_weighted_walk_above M d (p+1) m (by omega),real_weighted_walk_outside m d (p+1) m hm (by omega)]
    · rw [realWeightedWalk,realWeightedWalk,if_pos (by omega : j<M),if_pos (by omega : j<m)]
      by_cases hz:j=0
      · simp only [if_pos hz]
        rw [ih (j+1) (by omega) (by omega)]
      · simp only [if_neg hz]
        rw [ih (j-1) (by omega) (by omega),ih (j+1) (by omega) (by omega)]
/-- The transpose recursion, with down weight on the other side of the
edge. This is the orientation obtained directly by multiplying monic
orthogonal polynomials. -/
def realBackwardWalk (cap:ℕ) (d:ℕ→ℝ):ℕ→ℕ→ℝ
  | 0,j => if j=0 then 1 else 0
  | p+1,j => if j<cap then (if j=0 then 0 else d j*realBackwardWalk cap d p (j-1))+
      realBackwardWalk cap d p (j+1) else 0
def stepProduct (d:ℕ→ℝ) (j:ℕ):ℝ:=∏ i∈range j,d (i+1)
theorem step_product_succ (d:ℕ→ℝ) (j:ℕ):stepProduct d (j+1)=stepProduct d j*d (j+1):=by
  unfold stepProduct
  rw [prod_range_succ]
theorem real_backward_forward (cap:ℕ) (d:ℕ→ℝ) (p j:ℕ):
    realBackwardWalk cap d p j=stepProduct d j*realWeightedWalk cap d p j:=by
  induction p generalizing j with
  | zero=>
    by_cases h:j=0
    · simp [h,realBackwardWalk,realWeightedWalk,stepProduct]
    · simp [h,realBackwardWalk,realWeightedWalk]
  | succ p ih=>
    rw [realBackwardWalk,realWeightedWalk]
    by_cases h:j<cap
    · rw [if_pos h,if_pos h,ih,ih,step_product_succ]
      by_cases z:j=0
      · simp [z,stepProduct] <;> ring
      · rw [if_neg z,if_neg z]
        have E:stepProduct d j=stepProduct d (j-1)*d j:=by
          have H:=step_product_succ d (j-1)
          rw [show j-1+1=j by omega] at H
          exact H
        rw [E]
        ring
    · simp [h]
theorem real_backward_return (cap:ℕ) (d:ℕ→ℝ) (p:ℕ):
    realBackwardWalk cap d p 0=realWeightedWalk cap d p 0:=by
  rw [real_backward_forward]
  simp [stepProduct]
#print axioms real_weighted_walk_above
#print axioms real_weighted_walk_outside
#print axioms real_weighted_walk_cutoff
#print axioms step_product_succ
#print axioms real_backward_forward
#print axioms real_backward_return
end
end DecisionDispatch
