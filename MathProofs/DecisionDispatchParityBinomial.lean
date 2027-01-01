import MathProofs.DecisionDispatchParityPhase
namespace DecisionDispatch
open Finset
noncomputable section
/-- The first weighted alternating tail sum. The summation coordinate j+1
counts minority bits; the j=0 term of the original tail is zero. -/
theorem alternating_first_moment (N L:ℕ) (h:L≤N):
    (∑ j ∈ range (L+1),(-1:ℝ)^(j+1)*(Nat.choose (N+2) (j+1):ℝ)*(j+1:ℕ))=
      (-1:ℝ)^(L+1)*(N+2:ℕ)*(Nat.choose N L:ℝ) := by
  have E (j:ℕ):((-1:ℝ)^(j+1)*(Nat.choose (N+2) (j+1):ℝ)*(j+1:ℕ))=
      -(N+2:ℕ)*((-1:ℝ)^j*(Nat.choose (N+1) j:ℝ)):=by
    have A:=Nat.succ_mul_choose_eq (N+1) j
    have B:((N+2:ℕ):ℝ)*(Nat.choose (N+1) j:ℝ)=(Nat.choose (N+2) (j+1):ℝ)*(j+1:ℕ):=by exact_mod_cast A
    rw [pow_succ]
    linarith [congrArg (fun x:ℝ=>x*(-1:ℝ)^j) B]
  simp_rw [E]
  rw [←mul_sum,partial_alt_choose N L h,pow_succ]
  ring
/-- Second falling-factorial alternating tail sum. -/
theorem alternating_second_falling (N L:ℕ) (h:L≤N):
    (∑ j ∈ range (L+1),(-1:ℝ)^(j+2)*(Nat.choose (N+3) (j+2):ℝ)*(j+2:ℕ)*(j+1:ℕ))=
      (-1:ℝ)^(L+2)*(N+3:ℕ)*(N+2:ℕ)*(Nat.choose N L:ℝ) := by
  have E (j:ℕ):((-1:ℝ)^(j+2)*(Nat.choose (N+3) (j+2):ℝ)*(j+2:ℕ)*(j+1:ℕ))=
      ((N+3:ℕ):ℝ)*(N+2:ℕ)*((-1:ℝ)^j*(Nat.choose (N+1) j:ℝ)):=by
    have A:=Nat.succ_mul_choose_eq (N+2) (j+1)
    have B:((N+3:ℕ):ℝ)*(Nat.choose (N+2) (j+1):ℝ)=(Nat.choose (N+3) (j+2):ℝ)*(j+2:ℕ):=by exact_mod_cast A
    have C:((N+2:ℕ):ℝ)*(Nat.choose (N+1) j:ℝ)=(Nat.choose (N+2) (j+1):ℝ)*(j+1:ℕ):=by exact_mod_cast Nat.succ_mul_choose_eq (N+1) j
    rw [pow_add]
    norm_num
    calc
      _ = (-1:ℝ)^j*((Nat.choose (N+3) (j+2):ℝ)*(j+2:ℕ))*(j+1:ℕ):=by push_cast;ring
      _ = _ := by rw [←B];calc
        _ = ((N+3:ℕ):ℝ)*(-1:ℝ)^j*((Nat.choose (N+2) (j+1):ℝ)*(j+1:ℕ)):=by push_cast;ring
        _ = _ := by rw [←C];push_cast;ring
  simp_rw [E]
  rw [←mul_sum,partial_alt_choose N L h,pow_add]
  norm_num
  ring
#print axioms alternating_first_moment
#print axioms alternating_second_falling
end
end DecisionDispatch
