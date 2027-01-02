import MathProofs.DecisionDispatchDiagonalWalk
namespace DecisionDispatch
open Filter Topology
noncomputable section
theorem diagonal_backward_above (cap:ℕ) (d a:ℕ→ℝ) (p j:ℕ) (h:p<j):
    diagonalBackwardWalk cap d a p j=0:=by
  induction p generalizing j with
  | zero=>simp [diagonalBackwardWalk,show j≠0 by omega]
  | succ p ih=>
    rw [diagonalBackwardWalk]
    split_ifs with H Z
    · omega
    · rw [ih (j-1) (by omega),ih j (by omega),ih (j+1) (by omega)];ring
    · rfl
theorem diagonal_backward_outside (cap:ℕ) (d a:ℕ→ℝ) (p j:ℕ)
    (hc:0<cap) (h:cap≤j):diagonalBackwardWalk cap d a p j=0:=by
  cases p with
  | zero=>simp [diagonalBackwardWalk,show j≠0 by omega]
  | succ p=>simp [diagonalBackwardWalk,show ¬ j<cap by omega]
theorem diagonal_backward_cutoff (m M:ℕ) (d a:ℕ→ℝ) (p j:ℕ)
    (hm:0<m) (hM:m≤M) (hj:j≤m) (h:p+j<2*m):
    diagonalBackwardWalk M d a p j=diagonalBackwardWalk m d a p j:=by
  induction p generalizing j with
  | zero=>simp [diagonalBackwardWalk]
  | succ p ih=>
    by_cases hjm:j=m
    · subst j
      rw [diagonal_backward_above M d a (p+1) m (by omega),diagonal_backward_outside m d a (p+1) m hm (by omega)]
    · rw [diagonalBackwardWalk,diagonalBackwardWalk,if_pos (by omega : j<M),if_pos (by omega : j<m)]
      by_cases hz:j=0
      · simp only [if_pos hz]
        rw [ih j (by omega) (by omega),ih (j+1) (by omega) (by omega)]
      · simp only [if_neg hz]
        rw [ih (j-1) (by omega) (by omega),ih j (by omega) (by omega),ih (j+1) (by omega) (by omega)]
/-- Arbitrary bounded diagonal perturbations tending to zero, together
with normalized Krawtchouk off-diagonal coefficients, have the
Gaussian return moment at each fixed degree even as dimension grows. -/
theorem diagonal_growing_return_limit (a:ℕ→ℕ→ℝ)
    (ha:∀ j,Tendsto (fun n=>a n j) atTop (𝓝 0)) (p m:ℕ) (hm:0<m) (hp:p<2*m):
    Tendsto (fun n=>diagonalBackwardWalk (n+1) (normalizedKrawWeight n) (a n) p 0)
      atTop (𝓝 (hermiteWalk m p 0:ℝ)):=by
  apply (biased_diagonal_walk_limit m a ha p).congr'
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (diagonal_backward_cutoff m (n+1) (normalizedKrawWeight n) (a n) p 0 hm (by omega) (by omega) (by omega)).symm
#print axioms diagonal_backward_above
#print axioms diagonal_backward_outside
#print axioms diagonal_backward_cutoff
#print axioms diagonal_growing_return_limit
end
end DecisionDispatch
