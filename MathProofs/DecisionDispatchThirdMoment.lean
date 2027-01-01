import MathProofs.DecisionDispatchParityTail
import MathProofs.DecisionDispatchPenultimatePhase
namespace DecisionDispatch
open Finset
noncomputable section
theorem alternating_third_falling (N L:ℕ) (h:L≤N):
    (∑ j∈range (L+1),(-1:ℝ)^(j+3)*(Nat.choose (N+4) (j+3):ℝ)*(j+3:ℕ)*(j+2:ℕ)*(j+1:ℕ))=
      (-1:ℝ)^(L+3)*(N+4:ℕ)*(N+3:ℕ)*(N+2:ℕ)*(Nat.choose N L:ℝ):=by
  have E(j:ℕ):(-1:ℝ)^(j+3)*(Nat.choose (N+4) (j+3):ℝ)*(j+3:ℕ)*(j+2:ℕ)*(j+1:ℕ)=
      -((N+4:ℕ):ℝ)*(N+3:ℕ)*(N+2:ℕ)*((-1:ℝ)^j*(Nat.choose (N+1) j:ℝ)):=by
    have A:((N+4:ℕ):ℝ)*(Nat.choose (N+3) (j+2):ℝ)=(Nat.choose (N+4) (j+3):ℝ)*(j+3:ℕ):=by exact_mod_cast Nat.succ_mul_choose_eq (N+3) (j+2)
    have B:((N+3:ℕ):ℝ)*(Nat.choose (N+2) (j+1):ℝ)=(Nat.choose (N+3) (j+2):ℝ)*(j+2:ℕ):=by exact_mod_cast Nat.succ_mul_choose_eq (N+2) (j+1)
    have C:((N+2:ℕ):ℝ)*(Nat.choose (N+1) j:ℝ)=(Nat.choose (N+2) (j+1):ℝ)*(j+1:ℕ):=by exact_mod_cast Nat.succ_mul_choose_eq (N+1) j
    rw [pow_add]
    norm_num
    calc
      _ = -((-1:ℝ)^j)*((Nat.choose (N+4) (j+3):ℝ)*(j+3:ℕ))*(j+2:ℕ)*(j+1:ℕ):=by push_cast;ring
      _ = _ := by
        rw [←A]
        calc
          _ = -((-1:ℝ)^j)*(N+4:ℕ)*((Nat.choose (N+3) (j+2):ℝ)*(j+2:ℕ))*(j+1:ℕ):=by push_cast;ring
          _ = _ := by rw [←B];calc
            _ = -((-1:ℝ)^j)*(N+4:ℕ)*(N+3:ℕ)*((Nat.choose (N+2) (j+1):ℝ)*(j+1:ℕ)):=by push_cast;ring
            _ = _ := by rw [←C];push_cast;ring
  simp_rw [E]
  rw [←mul_sum,partial_alt_choose N L h,pow_add]
  norm_num
  ring
theorem third_falling_shift (N K:ℕ) (h:K≤N):
    (∑ j∈range (K+3),(-1:ℝ)^(j+1)*(Nat.choose (N+4) (j+1):ℝ)*(j+1:ℕ)*(j:ℝ)*((j:ℝ)-1))=
      (-1:ℝ)^(K+3)*(N+4:ℕ)*(N+3:ℕ)*(N+2:ℕ)*(Nat.choose N K:ℝ):=by
  rw [sum_range_succ']
  simp only [Nat.cast_zero,mul_zero,add_zero]
  rw [show K+3=K+2+1 by omega]
  -- after the first shift, split the initial j=0 term again
  rw [sum_range_succ']
  norm_num only [Nat.zero_add,Nat.cast_zero,Nat.cast_one,sub_self,mul_zero,zero_add,add_zero]
  rw [←alternating_third_falling N K h]
  apply sum_congr rfl
  intro j _
  push_cast
  ring
#print axioms alternating_third_falling
#print axioms third_falling_shift
end
end DecisionDispatch
