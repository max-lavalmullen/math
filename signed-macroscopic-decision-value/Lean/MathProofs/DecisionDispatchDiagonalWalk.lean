import MathProofs.DecisionDispatchWeightedWalkCutoff
namespace DecisionDispatch
open Filter Topology
noncomputable section
/-- Backward path recursion including the nonzero diagonal coefficient
of a biased finite Krawtchouk system. -/
def diagonalBackwardWalk (cap:ℕ) (d a:ℕ→ℝ):ℕ→ℕ→ℝ
  | 0,j=>if j=0 then 1 else 0
  | p+1,j=>if j<cap then (if j=0 then 0 else d j*diagonalBackwardWalk cap d a p (j-1))+
    a j*diagonalBackwardWalk cap d a p j+diagonalBackwardWalk cap d a p (j+1) else 0
theorem diagonal_backward_limit (cap:ℕ) (d a:ℕ→ℕ→ℝ) (b c:ℕ→ℝ)
    (hd:∀ j,Tendsto (fun n=>d n j) atTop (𝓝 (b j)))
    (ha:∀ j,Tendsto (fun n=>a n j) atTop (𝓝 (c j))) (p j:ℕ):
    Tendsto (fun n=>diagonalBackwardWalk cap (d n) (a n) p j) atTop
      (𝓝 (diagonalBackwardWalk cap b c p j)):=by
  induction p generalizing j with
  | zero=>simp only [diagonalBackwardWalk];exact tendsto_const_nhds
  | succ p ih=>
    by_cases h:j<cap
    · by_cases hz:j=0
      · simp only [diagonalBackwardWalk,if_pos h,if_pos hz,zero_add]
        exact ((ha j).mul (ih j)).add (ih (j+1))
      · simp only [diagonalBackwardWalk,if_pos h,if_neg hz]
        exact (((hd j).mul (ih (j-1))).add ((ha j).mul (ih j))).add (ih (j+1))
    · simp only [diagonalBackwardWalk,if_neg h];exact tendsto_const_nhds
theorem diagonal_zero_reduces (cap:ℕ) (d:ℕ→ℝ) (p j:ℕ):
    diagonalBackwardWalk cap d (fun _=>0) p j=realBackwardWalk cap d p j:=by
  induction p generalizing j with
  | zero=>rfl
  | succ p ih=>rw [diagonalBackwardWalk,realBackwardWalk];simp only [zero_mul,add_zero,ih]
theorem biased_diagonal_walk_limit (cap:ℕ) (a:ℕ→ℕ→ℝ)
    (ha:∀ j,Tendsto (fun n=>a n j) atTop (𝓝 0)) (p:ℕ):
    Tendsto (fun n=>diagonalBackwardWalk cap (normalizedKrawWeight n) (a n) p 0)
      atTop (𝓝 (hermiteWalk cap p 0:ℝ)):=by
  have H:=diagonal_backward_limit cap normalizedKrawWeight a (fun j=>(j:ℝ)) (fun _=>0)
    normalized_kraw_weight_limit ha p 0
  rw [diagonal_zero_reduces,real_backward_return,real_weighted_hermite] at H
  exact H
#print axioms diagonal_backward_limit
#print axioms diagonal_zero_reduces
#print axioms biased_diagonal_walk_limit
end
end DecisionDispatch
