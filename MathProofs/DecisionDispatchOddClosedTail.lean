import MathProofs.DecisionDispatchOddTailRatios
namespace DecisionDispatch
open Finset
noncomputable section
theorem alt_second_ratio (N K:ℕ) (h:K≤N):
    (∑ j∈range (K+2),altWeight (N+3) j*(j:ℝ))=
      altBase (N+3) (K+2)*fallingRatio₂ (N+3:ℕ) (K+2:ℕ):=by
  unfold altWeight
  rw [alternating_falling_shift N K h]
  unfold altBase fallingRatio₂
  rw [show N+3-2=N+1 by omega,show K+2-1=K+1 by omega]
  have Q:((N+1:ℕ):ℝ)*(Nat.choose N K:ℝ)=(Nat.choose (N+1) (K+1):ℝ)*(K+1:ℕ):=by
    exact_mod_cast Nat.succ_mul_choose_eq N K
  push_cast at *
  have H:(N:ℝ)+1≠0:=by positivity
  have E:((N:ℝ)+3)-2=(N:ℝ)+1:=by ring
  rw [E]
  rw [←mul_div_assoc]
  apply (eq_div_iff H).mpr
  linear_combination (-1:ℝ)^(K+2)*((N:ℝ)+3)*((N:ℝ)+2)*Q
theorem alt_third_ratio (N K:ℕ) (h:K≤N):
    (∑ j∈range (K+3),altWeight (N+4) j*(j:ℝ)*((j:ℝ)-1))=
      altBase (N+4) (K+3)*fallingRatio₃ (N+4:ℕ) (K+3:ℕ):=by
  unfold altWeight
  rw [third_falling_shift N K h]
  unfold altBase fallingRatio₃
  rw [show N+4-2=N+2 by omega,show K+3-1=K+2 by omega]
  have Q:((N+1:ℕ):ℝ)*(Nat.choose N K:ℝ)=(Nat.choose (N+1) (K+1):ℝ)*(K+1:ℕ):=by exact_mod_cast Nat.succ_mul_choose_eq N K
  have R:((N+2:ℕ):ℝ)*(Nat.choose (N+1) (K+1):ℝ)=(Nat.choose (N+2) (K+2):ℝ)*(K+2:ℕ):=by exact_mod_cast Nat.succ_mul_choose_eq (N+1) (K+1)
  push_cast at *
  have H:(N:ℝ)+1≠0:=by positivity
  have I:(N:ℝ)+2≠0:=by positivity
  have E:((N:ℝ)+4)-2=(N:ℝ)+2:=by ring
  have F:((N:ℝ)+4)-3=(N:ℝ)+1:=by ring
  rw [E,F,←mul_div_assoc]
  apply (eq_div_iff (mul_ne_zero I H)).mpr
  linear_combination (-1:ℝ)^(K+3)*((N:ℝ)+4)*((N:ℝ)+3)*((N:ℝ)+2)^2*Q +
    (-1:ℝ)^(K+3)*((N:ℝ)+4)*((N:ℝ)+3)*((N:ℝ)+2)*((K:ℝ)+1)*R
theorem alt_moments_closed (n L:ℕ) (hn:4≤n) (hL:2≤L) (hu:L-1≤n-2):
    oddTail n L r d=altBase n L*((1-2*d)*oddX n L-2*r*oddY n L):=by
  have A:=alt_first_general n L (by omega) (by omega) hu
  have B:=alt_second_ratio (n-3) (L-2) (by omega)
  rw [show n-3+3=n by omega,show L-2+2=L by omega] at B
  have C:(∑ j∈range L,altWeight n j*(j:ℝ)*((j:ℝ)-1))=
      altBase n L*fallingRatio₃ n L:=by
    by_cases h:3≤L
    · have D:=alt_third_ratio (n-4) (L-3) (by omega)
      rwa [show n-4+4=n by omega,show L-3+3=L by omega] at D
    · have E:L=2:=by omega
      subst L
      unfold altWeight fallingRatio₃
      norm_num [sum_range_succ]
  obtain ⟨D,E⟩:=raw_from_falling n L (altBase n L) A B C
  exact odd_tail_raw_moments n L r d (altBase n L) A D E
#print axioms alt_second_ratio
#print axioms alt_third_ratio
#print axioms alt_moments_closed
end
end DecisionDispatch
