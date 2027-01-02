import Mathlib.Tactic
namespace DecisionDispatch
/-- Integer-weighted nearest-neighbor walk on levels 0,...,cap−1.
An ascending step has weight 1; descending from j has weight j.
This is diagonally similar to the symmetric Hermite Jacobi matrix. -/
def hermiteWalk (cap:ℕ):ℕ→ℕ→ℕ
  | 0,j => if j=0 then 1 else 0
  | p+1,j => if j<cap then (if j=0 then 0 else hermiteWalk cap p (j-1))+
      (j+1)*hermiteWalk cap p (j+1) else 0
theorem hermite_walk_above_time (cap p j:ℕ) (h:p<j):hermiteWalk cap p j=0:=by
  induction p generalizing j with
  | zero=>simp [hermiteWalk,show j≠0 by omega]
  | succ p ih=>
    rw [hermiteWalk]
    split_ifs with h1 h2
    · omega
    · rw [ih (j-1) (by omega),ih (j+1) (by omega)];simp
    · rfl
theorem hermite_walk_diagonal (cap j:ℕ) (h:j<cap):hermiteWalk cap j j=1:=by
  induction j with
  | zero=>simp [hermiteWalk]
  | succ j ih=>
    rw [hermiteWalk,if_pos h,if_neg (by omega : j+1≠0),hermite_walk_above_time cap j (j+1+1) (by omega)]
    simpa using ih (by omega)
theorem hermite_walk_outside (cap p j:ℕ) (hcap:0<cap) (h:cap≤j):hermiteWalk cap p j=0:=by
  cases p with
  | zero=>simp [hermiteWalk,show j≠0 by omega]
  | succ p=>simp [hermiteWalk,show ¬ j<cap by omega]
/-- No returning walk can reach the deleted level before the
minimum traversal time 2m−j. -/
theorem hermite_walk_agree (m p j:ℕ) (hm:0<m) (hj:j≤m)
    (h:p+j<2*m):hermiteWalk (m+1) p j=hermiteWalk m p j:=by
  induction p generalizing j with
  | zero=>simp [hermiteWalk]
  | succ p ih=>
    by_cases hjm:j=m
    · subst j
      rw [hermite_walk_above_time (m+1) (p+1) m (by omega),hermite_walk_outside m (p+1) m hm (by omega)]
    · rw [hermiteWalk,hermiteWalk,if_pos (by omega : j<m+1),if_pos (by omega : j<m)]
      by_cases hz:j=0
      · simp only [if_pos hz]
        rw [ih (j+1) (by omega) (by omega)]
      · simp only [if_neg hz]
        rw [ih (j-1) (by omega) (by omega),ih (j+1) (by omega) (by omega)]
/-- At the first possible traversal time to the deleted level and back,
there is exactly one extra path; its weighted contribution is m!/j!. -/
theorem hermite_walk_first_difference (m p j:ℕ) (hm:0<m) (hj:j≤m)
    (h:p+j=2*m):
    hermiteWalk (m+1) p j*j.factorial=hermiteWalk m p j*j.factorial+m.factorial:=by
  induction p generalizing j with
  | zero=>omega
  | succ p ih=>
    by_cases hjm:j=m
    · subst j
      have E:p+1=m:=by omega
      rw [E,hermite_walk_diagonal (m+1) m (by omega),hermite_walk_outside m m m hm (by omega)]
      ring
    · rw [hermiteWalk,hermiteWalk,if_pos (by omega : j<m+1),if_pos (by omega : j<m)]
      have D:=ih (j+1) (by omega) (by omega)
      rw [Nat.factorial_succ] at D
      by_cases hz:j=0
      · simp only [if_pos hz]
        nlinarith [D]
      · simp only [if_neg hz]
        rw [hermite_walk_agree m p (j-1) hm (by omega) (by omega)]
        nlinarith [D]
/-- Exact short moments and first missing even moment of the two
successive Hermite truncations, with no asymptotic approximation. -/
theorem hermite_walk_first_even_deficit (m:ℕ) (hm:0<m):
    (∀ p<2*m,hermiteWalk (m+1) p 0=hermiteWalk m p 0) ∧
    hermiteWalk (m+1) (2*m) 0=hermiteWalk m (2*m) 0+m.factorial:=by
  constructor
  · intro p h;exact hermite_walk_agree m p 0 hm (by omega) (by omega)
  · simpa using hermite_walk_first_difference m (2*m) 0 hm (by omega) (by omega)
#print axioms hermite_walk_above_time
#print axioms hermite_walk_diagonal
#print axioms hermite_walk_outside
#print axioms hermite_walk_agree
#print axioms hermite_walk_first_difference
#print axioms hermite_walk_first_even_deficit
end DecisionDispatch
