import Mathlib.Tactic
namespace DecisionDispatch
noncomputable section
/-- Monic Hermite recurrence evaluated at x. The boundary equation for
a finite Jacobi eigenvector is h_m(x)=0. -/
def hermiteValue : ℕ→ℝ→ℝ
  | 0,_=>1
  | 1,x=>x
  | n+2,x=>x*hermiteValue (n+1) x-((n:ℝ)+1)*hermiteValue n x
theorem hermite_value_recurrence (n:ℕ) (x:ℝ):
    hermiteValue (n+2) x=x*hermiteValue (n+1) x-((n:ℝ)+1)*hermiteValue n x:=rfl
theorem hermite_value_parity (n:ℕ) (x:ℝ):
    hermiteValue n (-x)=(-1:ℝ)^n*hermiteValue n x:=by
  induction n using Nat.twoStepInduction with
  | zero=>simp [hermiteValue]
  | one=>simp [hermiteValue]
  | more n ih ih2=>
    rw [hermite_value_recurrence,hermite_value_recurrence,ih,ih2]
    rw [pow_succ,pow_succ]
    ring
/-- Consecutive boundary equations cannot share an eigenvalue, by the
nondegenerate backward recurrence ending at h_0=1. -/
theorem hermite_value_no_common (n:ℕ) (x:ℝ):
    ¬(hermiteValue n x=0∧hermiteValue (n+1) x=0):=by
  induction n with
  | zero=>simp [hermiteValue]
  | succ n ih=>
    rintro ⟨A,B⟩
    apply ih
    refine ⟨?_,A⟩
    rw [hermite_value_recurrence,A,mul_zero,zero_sub] at B
    have E:((n:ℝ)+1)≠0:=by positivity
    have Z:((n:ℝ)+1)*hermiteValue n x=0:=by linarith
    exact (mul_eq_zero.mp Z).resolve_left E
/-- Positive and negative roots have identical squared support, but
squared supports of successive truncations are disjoint. -/
theorem hermite_value_no_squared_common (n:ℕ) (x y:ℝ)
    (hx:hermiteValue n x=0) (hy:hermiteValue (n+1) y=0):
    x^2≠y^2:=by
  intro E
  have Z:(x-y)*(x+y)=0:=by nlinarith
  rcases mul_eq_zero.mp Z with h|h
  · have H:x=y:=by linarith
    exact hermite_value_no_common n x ⟨hx,by simpa [H] using hy⟩
  · have H:y= -x:=by linarith
    rw [H,hermite_value_parity] at hy
    have P:(-1:ℝ)^(n+1)≠0:=by positivity
    exact hermite_value_no_common n x ⟨hx,(mul_eq_zero.mp hy).resolve_left P⟩
theorem hermite_value_even_zero_nonzero (n:ℕ):
    hermiteValue (2*n) 0≠0:=by
  induction n with
  | zero=>simp [hermiteValue]
  | succ n ih=>
    rw [show 2*(n+1)=2*n+2 by omega,hermite_value_recurrence,zero_mul,zero_sub,neg_ne_zero]
    exact mul_ne_zero (by positivity) ih
theorem hermite_value_odd_zero (n:ℕ):
    hermiteValue (2*n+1) 0=0:=by
  induction n with
  | zero=>simp [hermiteValue]
  | succ n ih=>
    rw [show 2*(n+1)+1=(2*n+1)+2 by omega,hermite_value_recurrence,zero_mul,ih,mul_zero,sub_zero]
#print axioms hermite_value_recurrence
#print axioms hermite_value_parity
#print axioms hermite_value_no_common
#print axioms hermite_value_no_squared_common
#print axioms hermite_value_even_zero_nonzero
#print axioms hermite_value_odd_zero
end
end DecisionDispatch
