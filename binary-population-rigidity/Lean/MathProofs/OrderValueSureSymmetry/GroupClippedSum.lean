import MathProofs.OrderValueSureSymmetry.GroupRefinedSum
import MathProofs.OrderValueSureSymmetry.GroupClippedRankError
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α]
theorem groupGap_sum_clipped (U:Finset α)(p:α→Prop)[DecidablePred p]
    (q:ℝ)(q0:0≤q)(t:ℕ)(tp:0<t)(tm:t≤U.card)(k:ℕ)(kn:k≤U.card-t):
    q*((U.card:ℝ)-((t:ℝ)-1)/2-((U.card:ℝ)+1)/((groupCount p U:ℝ)+1))-
      (k:ℝ)*(q*((U.card:ℝ)+1)/((t:ℝ)*((groupCount p U:ℝ)+1)))-
      6*q*(((U.card:ℝ)+1)*((U.card:ℝ)+2)*((U.card:ℝ)+3))/
      ((t:ℝ)*(((groupCount p U:ℝ)+1)*((groupCount p U:ℝ)+2)*((groupCount p U:ℝ)+3)))/((k:ℝ)+1)-
      (groupCount p U:ℝ)/(t:ℝ)≤
      ∑ j∈range U.card,subsetAvg U (j+1) (groupGap q (1/(t:ℝ)) (j+1) p):=by
  let m:=U.card
  let a:ℝ:=groupCount p U
  have mp:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have tR:0<(t:ℝ):=by exact_mod_cast tp
  let P:ℝ:=q*((m:ℝ)+1)/((t:ℝ)*(a+1))
  let C:ℝ:=6*q*(((m:ℝ)+1)*((m:ℝ)+2)*((m:ℝ)+3))/((t:ℝ)*((a+1)*(a+2)*(a+3)))
  let A:ℝ:=a/((t:ℝ)*(m:ℝ))
  have low:(∑ j∈range t,(q*((j:ℝ)+1)/(t:ℝ)-P-A))≤
      ∑ j∈range t,subsetAvg U (j+1) (groupGap q (1/(t:ℝ)) (j+1) p):=by
    apply sum_le_sum
    intro j hj
    have H:j+1≤t:=Nat.succ_le_of_lt (mem_range.mp hj)
    simpa only [P,A,a,m,Nat.cast_succ] using groupGap_avg_refined_low U p q q0 (j+1) t (by omega) H (H.trans tm)
  have high:(∑ j∈range (m-t),(q-min P (C/((j:ℝ)+2)^2)-A))≤
      ∑ j∈range (m-t),subsetAvg U (t+j+1) (groupGap q (1/(t:ℝ)) (t+j+1) p):=by
    apply sum_le_sum
    intro j hj
    have H:=groupGap_avg_cubic_high U p q q0 (t+j+1) t tp (by omega) (by have J:=mem_range.mp hj;omega)
    have N:=groupGap_avg_near_high U p q q0 (t+j+1) t tp (by omega) (by have J:=mem_range.mp hj;omega)
    have E:6*q*(((m:ℝ)+1)*((m:ℝ)+2)*((m:ℝ)+3))/
        ((t:ℝ)*(((t+j+1:ℕ):ℝ)+1-(t:ℝ))^2*((a+1)*(a+2)*(a+3)))=C/((j:ℝ)+2)^2:=by
      push_cast
      have J:(t:ℝ)+(j:ℝ)+1+1-(t:ℝ)=(j:ℝ)+2:=by ring
      rw [J]
      dsimp [C];rw [div_div];ring
    change q-_ - A≤_ at H
    rw [E] at H
    change q-P-A≤_ at N
    rcases le_total P (C/((j:ℝ)+2)^2) with e|e
    · rw [min_eq_left e];exact N
    · rw [min_eq_right e];exact H
  have L:U.card=t+(m-t):=by dsimp [m];omega
  conv_rhs => rw [L,sum_range_add]
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,sum_const,nsmul_eq_mul,card_range] at low
  have E1:(∑ j∈range t,q*((j:ℝ)+1)/(t:ℝ))=q*((t:ℝ)+1)/2:=by
    calc
      _=(q/(t:ℝ))*(∑ j∈range t,((j:ℝ)+1)):=by rw [mul_sum];apply sum_congr rfl;intros;ring
      _=_:=by rw [sum_succ_cast];field_simp;ring
  rw [E1] at low
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,sum_const,nsmul_eq_mul,card_range] at high
  have E:(∑ j∈range (m-t),min P (C/((j:ℝ)+2)^2))≤(k:ℝ)*P+C/((k:ℝ)+1):=
    clipped_rank_error P C (by dsimp [P];positivity) (by dsimp [C];positivity) k (m-t) kn
  have L2:(t:ℝ)+((m-t:ℕ):ℝ)=m:=by rw [Nat.cast_sub (by omega : t≤m)];ring
  have E2:(t:ℝ)*P=q*((m:ℝ)+1)/(a+1):=by dsimp [P];field_simp;ring
  have E3:(m:ℝ)*A=a/(t:ℝ):=by dsimp [A];field_simp;ring
  change _≤_+_
  dsimp [m] at *
  rw [E2] at low
  change _-_ - (t:ℝ)*A≤_ at low
  change _- (∑ j∈range (U.card-t),min P (C/((j:ℝ)+2)^2))-((U.card-t:ℕ):ℝ)*A≤_ at high
  change q*((U.card:ℝ)-((t:ℝ)-1)/2-((U.card:ℝ)+1)/(a+1))-(k:ℝ)*P-C/((k:ℝ)+1)-a/(t:ℝ)≤_
  have EQ:(t:ℝ)*A+((U.card-t:ℕ):ℝ)*A=a/(t:ℝ):=by rw [←add_mul,L2,E3]
  have Qeq : (q*((t:ℝ)+1)/2)+((U.card-t:ℕ):ℝ)*q=q*((U.card:ℝ)-((t:ℝ)-1)/2):=by nlinarith only [congrArg (fun x:ℝ=>q*x) L2]
  have Qeq2:q*((U.card:ℝ)-((t:ℝ)-1)/2-((U.card:ℝ)+1)/(a+1))=q*((U.card:ℝ)-((t:ℝ)-1)/2)-q*((U.card:ℝ)+1)/(a+1):=by ring
  rw [Qeq2]
  linarith only [low,high,E,EQ,Qeq]
#print axioms groupGap_sum_clipped
end
end HeterogeneousSure
end OrderValue
