import MathProofs.OrderValueSureSymmetry.GroupExactReciprocal
import MathProofs.OrderValueSureSymmetry.GroupGapAverage
import MathProofs.OrderValueSureSymmetry.GroupGapSum
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α]

/-- Difference from the linear low-rank baseline. The rank sum of r+1
for r=1,...,t is t(t+3)/2, not t(t+1)/2. -/
theorem group_low_unclipped_exact (U:Finset α)(p:α→Prop)[DecidablePred p]
    (q:ℝ)(t:ℕ)(tp:0<t)(tm:t≤U.card):
    let l:ℕ:=(U.filter (fun i=>¬p i)).card
    let a:ℝ:=groupCount p U
    let m:ℝ:=U.card
    (∑ j∈range t,subsetAvg U (j+1) (fun T=>(((j:ℝ)+2)*q*(groupCount p T:ℝ))/(t*(groupCount p T+1))))=
      q*((t:ℝ)+3)/2-q*(m+1)/(a+1)+
      q*(m+1)/((t:ℝ)*(a+1))*(∑ j∈range t,noHitLow l (U.card+1) (j+2)):=by
  dsimp only
  let m:ℝ:=U.card
  let a:ℝ:=groupCount p U
  let l:ℕ:=(U.filter (fun i=>¬p i)).card
  have tR:0<(t:ℝ):=by exact_mod_cast tp
  let P:ℝ:=q*(m+1)/((t:ℝ)*(a+1))
  have E(j:ℕ)(hj:j∈range t):
      subsetAvg U (j+1) (fun T=>(((j:ℝ)+2)*q*(groupCount p T:ℝ))/(t*(groupCount p T+1)))=
      q*((j:ℝ)+2)/(t:ℝ)-P*(1-noHitLow l (U.card+1) (j+2)):=by
    have hr:j+1≤U.card:=by have J:=mem_range.mp hj;omega
    have L:=inverse_count_exact_average U p (j+1) hr
    have Eq:subsetAvg U (j+1) (fun T=>(((j:ℝ)+2)*q*(groupCount p T:ℝ))/(t*(groupCount p T+1)))=
        q*((j:ℝ)+2)/(t:ℝ)-q*((j:ℝ)+2)/(t:ℝ)*subsetAvg U (j+1) (fun T=>1/((groupCount p T:ℝ)+1)):=by
      calc
        _=subsetAvg U (j+1) (fun T=>q*((j:ℝ)+2)/(t:ℝ)-q*((j:ℝ)+2)/(t:ℝ)*(1/((groupCount p T:ℝ)+1))) :=by
          apply subsetAvg_congr;intro T h
          push_cast
          field_simp;ring
        _=_:=by rw [subsetAvg_sub,subsetAvg_const U (j+1) hr,subsetAvg_mul]
    rw [Eq,L]
    change _ = _ - P * (1-noHitLow l (U.card+1) (j+2))
    unfold noHitLow
    push_cast
    dsimp [P,l,a,m]
    field_simp;ring
  rw [sum_congr rfl E,sum_sub_distrib,←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range]
  have S:(∑ j∈range t,q*((j:ℝ)+2)/(t:ℝ))=q*((t:ℝ)+3)/2:=by
    calc
      _=(q/(t:ℝ))*(∑ j∈range t,((j:ℝ)+1+1)):=by rw [mul_sum];apply sum_congr rfl;intro j h;ring
      _=_:=by rw [sum_add_distrib,sum_succ_cast,sum_const,nsmul_eq_mul,card_range];field_simp;ring
  rw [S]
  change _=q*((t:ℝ)+3)/2-q*(m+1)/(a+1)+P*_
  have PP:P*(t:ℝ)=q*(m+1)/(a+1):=by dsimp [P];field_simp;ring
  rw [mul_sub,mul_one,PP]
  ring

theorem noHitLow_shifted_sum (l m t:ℕ)(lm:l≤m+1)(tm:t≤m):
    (∑ j∈range t,noHitLow l (m+1) (j+2))=
      ((m:ℝ)+2)/((m:ℝ)+2-(l:ℝ))*(1-noHitLow l (m+2) (t+2))-1-(l:ℝ)/((m:ℝ)+1):=by
  have S:=noHitLow_sum l (m+1) (t+2) lm (by omega)
  rw [show t+2=2+t by omega,sum_range_add] at S
  have H:(∑ j∈range 2,noHitLow l (m+1) j)=1+(l:ℝ)/((m:ℝ)+1):=by
    simp [sum_range_succ,noHitLow]
  rw [H] at S
  simp only [Nat.cast_add,Nat.cast_one] at S
  have E:1+(1:ℝ)=2:=by norm_num
  rw [show (m:ℝ)+1+1=(m:ℝ)+2 by ring] at S
  have T:(∑ j∈range t,noHitLow l (m+1) (2+j))=∑ j∈range t,noHitLow l (m+1) (j+2):=by apply sum_congr rfl;intro i hi; congr 1; omega
  rw [T,show 2+t=t+2 by omega] at S
  linarith only [S]

#print axioms group_low_unclipped_exact
#print axioms noHitLow_shifted_sum
end
end HeterogeneousSure
end OrderValue
