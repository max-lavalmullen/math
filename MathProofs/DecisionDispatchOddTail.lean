import MathProofs.DecisionDispatchOddReadout
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
def oddExcess (n:ℕ) (r d:ℝ) (j:ℕ):ℝ:=
  parityExcess n r d j*((n:ℝ)-2*(j:ℝ))
def oddTail (n L:ℕ) (r d:ℝ):ℝ:=
  ∑ j∈range L,(-1:ℝ)^(j+1)*(Nat.choose n (j+1):ℝ)*(j+1:ℕ)*
    ((n:ℝ)-2*(j+1:ℕ))*(1-2*d-2*r*(j+1:ℕ))
theorem symmetric_odd_tail_sum (m:ℕ) (f:ℕ → ℝ)
    (sym:∀ j,j ≤ 2*m+1 → f (2*m+1-j)=f j):
    (∑ j∈range (2*m+2),f j)=2*(∑ j∈range (m+1),f j):=by
  have H:(∑ j∈range (m+1),f (m+1+j))=∑ j∈range (m+1),f j:=by
    rw [←sum_range_reflect (fun j=>f (m+1+j)) (m+1)]
    apply sum_congr rfl;intro j hj
    have J:=mem_range.mp hj
    rw [show m+1+(m+1-1-j)=2*m+1-j by omega,sym j (by omega)]
  rw [show 2*m+2=(m+1)+(m+1) by omega,sum_range_add,H]
  ring
theorem odd_excess_reflect (m:ℕ) (r d:ℝ) (j:ℕ) (hj:j ≤ 2*m+1):
    oddExcess (2*m+1) r d (2*m+1-j)=oddExcess (2*m+1) r d j:=by
  unfold oddExcess parityExcess
  have P:(-1:ℝ)^(2*m+1-j)= -((-1:ℝ)^j):=by
    have A:(-1:ℝ)^((2*m+1-j)+j)= -1:=by rw [Nat.sub_add_cancel hj,pow_succ,pow_mul];norm_num
    rw [pow_add] at A
    have B:(-1:ℝ)^j*(-1:ℝ)^j=1:=by rw [←pow_add,show j+j=2*j by omega,pow_mul];norm_num
    have C:(-1:ℝ)^j≠0:=pow_ne_zero _ (by norm_num)
    apply mul_right_cancel₀ C
    rw [A,neg_mul,B]
  have K:((2*m+1-j:ℕ):ℝ)=(2*m+1:ℕ)-(j:ℝ):=Nat.cast_sub hj
  rw [P,Nat.choose_symm hj,K]
  have A:((2*m+1:ℕ):ℝ)-(2:ℝ)*((2*m+1:ℕ)-(j:ℝ))= -(((2*m+1:ℕ):ℝ)-(2:ℝ)*j):=by ring
  rw [A,abs_neg]
  ring
theorem odd_excess_lower (m j:ℕ) (r d:ℝ) (mass:d+(2*m+1:ℕ)*r=1)
    (hj:j ≤ m):
    oddExcess (2*m+1) r d j=
      (-1:ℝ)^j*(Nat.choose (2*m+1) j:ℝ)*(2*(j:ℝ)*max (1-2*d-2*r*(j:ℝ)) 0/(2*m+1:ℕ))*
      (((2*m+1:ℕ):ℝ)-2*(j:ℝ)):=by
  unfold oddExcess parityExcess
  have J:(j:ℝ) ≤ (m:ℝ):=by exact_mod_cast hj
  have H:0 ≤ ((2*m+1:ℕ):ℝ)-2*(j:ℝ):=by push_cast;linarith
  rw [abs_of_nonneg H]
  have E:r*(((2*m+1:ℕ):ℝ)-2*(j:ℝ))-d=1-2*d-2*r*(j:ℝ):=by nlinarith
  rw [E]
  ring
theorem odd_excess_active_sum (m L:ℕ) (r d:ℝ)
    (mass:d+(2*m+1:ℕ)*r=1) (hL:L ≤ m)
    (inside:∀ j,0<j → j ≤ L → 0 ≤ 1-2*d-2*r*(j:ℝ))
    (outside:∀ j,L<j → j ≤ m → 1-2*d-2*r*(j:ℝ) ≤ 0):
    (∑ j∈range (2*m+2),oddExcess (2*m+1) r d j)=4/(2*m+1:ℕ)*oddTail (2*m+1) L r d :=by
  rw [symmetric_odd_tail_sum m _ (fun j h=>odd_excess_reflect m r d j h)]
  have E:(∑ j∈range (m+1),oddExcess (2*m+1) r d j)=∑ j∈range (L+1),oddExcess (2*m+1) r d j:=by
    symm
    apply sum_subset (range_mono (by omega))
    intro j hj hnot
    have A:=mem_range.mp hj
    have B:L<j:=by simpa only [mem_range,not_lt] using hnot
    rw [odd_excess_lower m j r d mass (by omega),max_eq_right (outside j B (by omega))]
    ring
  rw [E,sum_range_succ']
  have H:oddExcess (2*m+1) r d 0=0:=by
    rw [odd_excess_lower m 0 r d mass (Nat.zero_le _)];norm_num
  rw [H,add_zero]
  unfold oddTail
  rw [mul_sum,mul_sum]
  apply sum_congr rfl;intro j hj
  have A:=mem_range.mp hj
  rw [odd_excess_lower m (j+1) r d mass (by omega),max_eq_left (inside (j+1) (by omega) (by omega))]
  ring
theorem odd_top_coefficient_tail (m L:ℕ) (r d:ℝ) (hn:Fintype.card J=2*m+1) (hm:2 ≤ m)
    (hr:0 ≤ r) (hd:0 ≤ d) (mass:d+(2*m+1:ℕ)*r=1) (hL:L ≤ m)
    (inside:∀ j,0<j → j ≤ L → 0 ≤ 1-2*d-2*r*(j:ℝ))
    (outside:∀ j,L<j → j ≤ m → 1-2*d-2*r*(j:ℝ) ≤ 0) (i:J):
    ((Fintype.card J:ℝ)*walshCoeff (factScore r d) (omitSet i))=
      (4/(2*m+1:ℕ)*oddTail (2*m+1) L r d)/(2:ℝ)^(2*m+1):=by
  let g:ℝ → ℝ:=fun k=>((Fintype.card J:ℝ)-k)*max (r*k-d) 0/(Fintype.card J:ℝ)
  have P:0<(Fintype.card J:ℝ):=by exact_mod_cast (show 0<Fintype.card J by omega)
  have M:d+(Fintype.card J:ℝ)*r=1:=by rw [hn];exact mass
  have G(x:J → Bool):factScore r d x=(d+r*factSquare x/(Fintype.card J:ℝ))+g (factMagnitude x):=by
    exact slice_excess _ r d _ P hr hd (fact_magnitude_bounds x).1 (fact_magnitude_bounds x).2 M
  have Q(j:J):walshCoeff (factScore (J:=J) r d) (omitSet j)=
       walshCoeff (fun x:J → Bool=>g (factMagnitude x)) (omitSet j):=by
    have T:walshCoeff (factScore (J:=J) r d) (omitSet j)=
        walshCoeff (fun x:J → Bool=>d+r*factSquare x/(Fintype.card J:ℝ)) (omitSet j)+
        walshCoeff (fun x:J → Bool=>g (factMagnitude x)) (omitSet j):=by
      unfold walshCoeff
      simp_rw [G,add_mul,sum_add_distrib,add_div]
    rw [T,quadratic_baseline_high_zero r d _ (by rw [omit_set_card,hn];omega),zero_add]
  have H:(∑ j:J,walshCoeff (factScore r d) (omitSet j))=
      (Fintype.card J:ℝ)*walshCoeff (factScore r d) (omitSet i):=by
    simp_rw [omit_coeff_symmetric r d _ i,sum_const,card_univ,nsmul_eq_mul]
  rw [←H]
  simp_rw [Q]
  rw [omit_sum_radial,hn]
  unfold g
  rw [hn]
  have E:(∑ j∈range (2*m+1+1),(Nat.choose (2*m+1) j:ℝ)*
      ((-1:ℝ)^j*(((2*m+1:ℕ):ℝ)-2*(j:ℝ))*((((2*m+1:ℕ):ℝ)-|((2*m+1:ℕ):ℝ)-2*(j:ℝ)|)*
      max (r*(|((2*m+1:ℕ):ℝ)-2*(j:ℝ)|)-d) 0/(2*m+1:ℕ))))=
      ∑ j∈range (2*m+2),oddExcess (2*m+1) r d j:=by
    apply sum_congr rfl;intro j _;unfold oddExcess parityExcess;ring
  rw [E,odd_excess_active_sum m L r d mass hL inside outside]
#print axioms symmetric_odd_tail_sum
#print axioms odd_excess_reflect
#print axioms odd_excess_lower
#print axioms odd_excess_active_sum
#print axioms odd_top_coefficient_tail
end
end DecisionDispatch
