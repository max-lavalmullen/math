import MathProofs.DecisionDispatchParityTail
import MathProofs.DecisionDispatchNoisySlice
import Mathlib.Algebra.BigOperators.Intervals
namespace DecisionDispatch
open Finset
noncomputable section
theorem symmetric_even_tail_sum (m:ℕ) (f:ℕ→ℝ)
    (sym:∀ j,j≤2*m→f (2*m-j)=f j) (mid:f m=0):
    (∑ j∈range (2*m+1),f j)=2*(∑ j∈range m,f j) := by
  have H:(∑ j∈range m,f (m+1+j))=∑ j∈range m,f j:=by
    rw [←sum_range_reflect (fun j=>f (m+1+j)) m]
    apply sum_congr rfl;intro j hj
    have J:=mem_range.mp hj
    rw [show m+1+(m-1-j)=2*m-j by omega,sym j (by omega)]
  rw [show 2*m+1=(m+1)+m by omega,sum_range_add,H,sum_range_succ,mid,add_zero]
  ring
def parityExcess (n:ℕ) (r d:ℝ) (j:ℕ):ℝ:=
  (-1:ℝ)^j*(Nat.choose n j:ℝ)*(((n:ℝ)-|(n:ℝ)-2*(j:ℝ)|)*max (r*|(n:ℝ)-2*(j:ℝ)|-d) 0/(n:ℝ))
theorem parity_excess_reflect (m:ℕ) (r d:ℝ) (j:ℕ) (hj:j≤2*m):
    parityExcess (2*m) r d (2*m-j)=parityExcess (2*m) r d j := by
  unfold parityExcess
  have P:(-1:ℝ)^(2*m-j)=(-1:ℝ)^j:=by
    have A:(-1:ℝ)^((2*m-j)+j)=1:=by rw [Nat.sub_add_cancel hj,pow_mul];norm_num
    rw [pow_add] at A
    have B:(-1:ℝ)^j*(-1:ℝ)^j=1:=by rw [←pow_add,show j+j=2*j by omega,pow_mul];norm_num
    have C:(-1:ℝ)^j≠0:=pow_ne_zero _ (by norm_num)
    exact mul_right_cancel₀ C (A.trans B.symm)
  have K:((2*m-j:ℕ):ℝ)=(2*m:ℕ)-(j:ℝ):=Nat.cast_sub hj
  rw [P,Nat.choose_symm hj,K]
  have A:|(2*m:ℕ)-(2:ℝ)*((2*m:ℕ)-(j:ℝ))|=|(2*m:ℕ)-(2:ℝ)*j|:=by
    rw [show ((2*m:ℕ):ℝ)-(2:ℝ)*((2*m:ℕ)-(j:ℝ))= -((2*m:ℕ)-(2:ℝ)*j) by ring,abs_neg]
  rw [A]
theorem parity_excess_mid (m:ℕ) (r d:ℝ) (hd:0≤d):
    parityExcess (2*m) r d m=0 := by
  unfold parityExcess
  push_cast
  rw [sub_self,abs_zero,mul_zero,zero_sub,max_eq_right (neg_nonpos.mpr hd)]
  ring
theorem parity_excess_lower_formula (m j:ℕ) (r d:ℝ) (mass:d+(2*m:ℕ)*r=1)
    (hm:0<m) (hj:j≤m):
    parityExcess (2*m) r d j=
      (-1:ℝ)^j*(Nat.choose (2*m) j:ℝ)*(2*(j:ℝ)*max (1-2*d-2*r*(j:ℝ)) 0/(2*m:ℕ)) := by
  unfold parityExcess
  have J:(j:ℝ)≤(m:ℝ):=by exact_mod_cast hj
  have H:0≤((2*m:ℕ):ℝ)-2*(j:ℝ):=by push_cast;linarith
  rw [abs_of_nonneg H]
  have E:r*(((2*m:ℕ):ℝ)-2*(j:ℝ))-d=1-2*d-2*r*(j:ℝ):=by nlinarith
  rw [E]
  ring
/-- Exact symmetric active tail, with strict positive criterion and no
assumption about the final boundary equality. -/
theorem parity_excess_active_sum (m L:ℕ) (r d:ℝ) (hm:0<m) (hd:0≤d)
    (mass:d+(2*m:ℕ)*r=1) (hL:L<m)
    (inside:∀ j,0<j→j≤L→0≤1-2*d-2*r*(j:ℝ))
    (outside:∀ j,L<j→j<m→1-2*d-2*r*(j:ℝ)≤0):
    (∑ j∈range (2*m+1),parityExcess (2*m) r d j)=4/(2*m:ℕ)*altTail (2*m) L r d := by
  rw [symmetric_even_tail_sum m _ (fun j h=>parity_excess_reflect m r d j h) (parity_excess_mid m r d hd)]
  have E:(∑ j∈range m,parityExcess (2*m) r d j)=∑ j∈range (L+1),parityExcess (2*m) r d j:=by
    symm
    apply sum_subset (range_mono (by omega))
    intro j hj hnot
    have A:=mem_range.mp hj
    have B:L<j:=by simpa only [mem_range,not_lt] using hnot
    rw [parity_excess_lower_formula m j r d mass hm A.le,max_eq_right (outside j B A)]
    ring
  rw [E,sum_range_succ']
  have H:parityExcess (2*m) r d 0=0:=by
    rw [parity_excess_lower_formula m 0 r d mass hm (Nat.zero_le _)];norm_num
  rw [H,add_zero]
  unfold altTail
  rw [mul_sum,mul_sum]
  apply sum_congr rfl;intro j hj
  have A:=mem_range.mp hj
  rw [parity_excess_lower_formula m (j+1) r d mass hm (by omega),max_eq_left (inside (j+1) (by omega) (by omega))]
  ring
#print axioms symmetric_even_tail_sum
#print axioms parity_excess_reflect
#print axioms parity_excess_mid
#print axioms parity_excess_lower_formula
#print axioms parity_excess_active_sum
end
end DecisionDispatch
