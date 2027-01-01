import MathProofs.DecisionDispatchParityBinomial
namespace DecisionDispatch
open Finset
noncomputable section
def altTail (n L:ℕ) (r d:ℝ):ℝ:=
  ∑ j∈range L,(-1:ℝ)^(j+1)*(Nat.choose n (j+1):ℝ)*(j+1:ℕ)*(1-2*d-2*r*(j+1:ℕ))
theorem altTail_one (n:ℕ) (r d:ℝ):
    altTail n 1 r d= -(n:ℝ)*(1-2*d-2*r):=by simp [altTail]
theorem alternating_falling_shift (N K:ℕ) (h:K≤N):
    (∑ j∈range (K+2),(-1:ℝ)^(j+1)*(Nat.choose (N+3) (j+1):ℝ)*(j+1:ℕ)*(j:ℝ))=
      (-1:ℝ)^(K+2)*(N+3:ℕ)*(N+2:ℕ)*(Nat.choose N K:ℝ) := by
  rw [sum_range_succ']
  simp only [Nat.cast_zero,mul_zero,add_zero]
  exact alternating_second_falling N K h
/-- Closed alternating tail, including all partial active cells L≥2. -/
theorem altTail_closed_succ (N K:ℕ) (h:K≤N) (r d:ℝ):
    altTail (N+3) (K+2) r d =
      (-1:ℝ)^(K+2)*(N+3:ℕ)*(Nat.choose (N+1) (K+1):ℝ)*
      (1-2*d-2*r*(((N+2:ℕ):ℝ)*(K+1:ℕ)/(N+1:ℕ)+1)) := by
  let A:ℝ:=(-1:ℝ)^(K+2)*(N+3:ℕ)*(Nat.choose (N+1) (K+1):ℝ)
  have X:∑ j∈range (K+2),(-1:ℝ)^(j+1)*(Nat.choose (N+3) (j+1):ℝ)*(j+1:ℕ)=A := by
    exact alternating_first_moment (N+1) (K+1) (by omega)
  have Y:=alternating_falling_shift N K h
  have Q:((N+1:ℕ):ℝ)*(Nat.choose N K:ℝ)=(Nat.choose (N+1) (K+1):ℝ)*(K+1:ℕ):=by
    exact_mod_cast Nat.succ_mul_choose_eq N K
  have Z:(∑ j∈range (K+2),(-1:ℝ)^(j+1)*(Nat.choose (N+3) (j+1):ℝ)*(j+1:ℕ)*(j:ℝ))=
      A*((N+2:ℕ):ℝ)*(K+1:ℕ)/(N+1:ℕ) := by
    rw [Y]
    have P:((N+1:ℕ):ℝ)≠0:=by positivity
    apply (eq_div_iff P).mpr
    unfold A
    calc
      _ = (-1:ℝ)^(K+2)*(N+3:ℕ)*(N+2:ℕ)*(((N+1:ℕ):ℝ)*(Nat.choose N K:ℝ)):=by ring
      _ = _ := by rw [Q];ring
  unfold altTail
  calc
    _ = ∑ j∈range (K+2),((1-2*d-2*r)*((-1:ℝ)^(j+1)*(Nat.choose (N+3) (j+1):ℝ)*(j+1:ℕ))-
        2*r*((-1:ℝ)^(j+1)*(Nat.choose (N+3) (j+1):ℝ)*(j+1:ℕ)*(j:ℝ))) := by
      apply sum_congr rfl;intro j _;push_cast;ring
    _ = _ := by
      rw [sum_sub_distrib,←mul_sum,←mul_sum,X,Z]
      change _=A*_
      ring
#print axioms altTail_one
#print axioms alternating_falling_shift
#print axioms altTail_closed_succ
end
end DecisionDispatch
