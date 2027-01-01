import MathProofs.DecisionDispatchOddTail
import MathProofs.DecisionDispatchOddPhase
import MathProofs.DecisionDispatchThirdMoment
namespace DecisionDispatch
open Finset
noncomputable section
def altWeight (n j:ℕ):ℝ:=(-1:ℝ)^(j+1)*(Nat.choose n (j+1):ℝ)*(j+1:ℕ)
def altBase (n L:ℕ):ℝ:=(-1:ℝ)^L*(n:ℝ)*(Nat.choose (n-2) (L-1):ℝ)
theorem alt_base_ne (n L:ℕ) (h:1≤L) (hu:L-1≤n-2) (hn:0<n):altBase n L≠0:=by
  unfold altBase
  have P:(Nat.choose (n-2) (L-1):ℝ)≠0:=by exact_mod_cast (Nat.choose_pos hu).ne'
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast hn.ne')) P
theorem alt_first_general (n L:ℕ) (hn:2≤n) (h:1≤L) (hu:L-1≤n-2):
    (∑ j∈range L,altWeight n j)=altBase n L:=by
  have H:=alternating_first_moment (n-2) (L-1) hu
  have E:n-2+2=n:=by omega
  have F:L-1+1=L:=by omega
  rw [E,F] at H
  exact H
theorem odd_tail_raw_moments (n L:ℕ) (r d:ℝ) (a:ℝ)
    (h0:(∑ j∈range L,altWeight n j)=a)
    (h1:(∑ j∈range L,altWeight n j*((j+1:ℕ):ℝ))=a*rawRatio₂ n L)
    (h2:(∑ j∈range L,altWeight n j*((j+1:ℕ):ℝ)^2)=a*rawRatio₃ n L):
    oddTail n L r d=a*((1-2*d)*oddX n L-2*r*oddY n L):=by
  unfold oddTail oddX oddY
  calc
    _ = ∑ j∈range L,((1-2*d)*(n:ℝ)*altWeight n j-
       (2*(1-2*d)+2*r*(n:ℝ))*(altWeight n j*((j+1:ℕ):ℝ))+
       4*r*(altWeight n j*((j+1:ℕ):ℝ)^2)):=by
      apply sum_congr rfl;intro j _;unfold altWeight;ring
    _=_:=by rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum,h0,h1,h2];ring
/-- Exact raw second and third weighted alternating moments expressed by
falling ratios, conditional only on the elementary adjacent choose ratios. -/
theorem raw_from_falling (n L:ℕ) (a:ℝ)
    (h0:(∑ j∈range L,altWeight n j)=a)
    (h1:(∑ j∈range L,altWeight n j*(j:ℝ))=a*fallingRatio₂ n L)
    (h2:(∑ j∈range L,altWeight n j*(j:ℝ)*((j:ℝ)-1))=a*fallingRatio₃ n L):
    (∑ j∈range L,altWeight n j*((j+1:ℕ):ℝ))=a*rawRatio₂ n L ∧
    (∑ j∈range L,altWeight n j*((j+1:ℕ):ℝ)^2)=a*rawRatio₃ n L:=by
  constructor
  · calc
      _ = ∑ j∈range L,(altWeight n j+altWeight n j*(j:ℝ)):=by
        apply sum_congr rfl;intro j _;push_cast;ring
      _=_:=by rw [sum_add_distrib,h0,h1];unfold rawRatio₂;ring
  · calc
      _ = ∑ j∈range L,(altWeight n j+3*(altWeight n j*(j:ℝ))+altWeight n j*(j:ℝ)*((j:ℝ)-1)):=by
        apply sum_congr rfl;intro j _;push_cast;ring
      _=_:=by rw [sum_add_distrib,sum_add_distrib,←mul_sum,h0,h1,h2];unfold rawRatio₃;ring
#print axioms alt_base_ne
#print axioms alt_first_general
#print axioms odd_tail_raw_moments
#print axioms raw_from_falling
end
end DecisionDispatch
