import MathProofs.OrderValueSureSymmetry.GroupRefinedGap
import MathProofs.OrderValueSureSymmetry.GroupGapSum
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α]

theorem groupGap_avg_refined_low (U:Finset α)(p:α→Prop)[DecidablePred p]
    (q:ℝ)(q0:0≤q)(r t:ℕ)(rp:0<r)(rt:r≤t)(hr:r≤U.card):
    q*(r:ℝ)/(t:ℝ)-q*((U.card:ℝ)+1)/((t:ℝ)*((groupCount p U:ℝ)+1))-
      (groupCount p U:ℝ)/((t:ℝ)*(U.card:ℝ))≤
      subsetAvg U r (groupGap q (1/(t:ℝ)) r p):=by
  have rpR:0<(r:ℝ):=by exact_mod_cast rp
  have tpR:0<(t:ℝ):=by exact_mod_cast (show 0<t by omega)
  let s:ℝ:=1/(t:ℝ)
  have s0:0≤s:=by positivity
  have rle:s*(r:ℝ)≤1:=by dsimp [s];rw [one_div,mul_comm,←div_eq_mul_inv];exact (div_le_one tpR).mpr (by exact_mod_cast rt)
  have L:=subsetAvg_mono U r (fun T=>q*min 1 (s*r)-q*s*((r:ℝ)+1)/((groupCount p T:ℝ)+1)-s*(groupCount p T:ℝ)/(r:ℝ)) (groupGap q s r p)
      (fun T _=>group_min_small q s r (groupCount p T) q0 s0 rpR (Nat.cast_nonneg _))
  have M:=group_count_mean U p r hr rp
  have E1:subsetAvg U r (fun T=>s*(groupCount p T:ℝ)/(r:ℝ))=s*(groupCount p U:ℝ)/(U.card:ℝ):=by
    calc
      _=subsetAvg U r (fun T=>s*((groupCount p T:ℝ)/(r:ℝ))):=by apply subsetAvg_congr;intros;ring
      _=_:=by rw [subsetAvg_mul,M];ring
  rw [subsetAvg_sub,subsetAvg_sub,subsetAvg_const U r hr,E1,min_eq_right rle] at L
  have I:=inverse_count_average_le U p r hr
  have E:subsetAvg U r (fun T=>q*s*((r:ℝ)+1)/((groupCount p T:ℝ)+1))≤
        q*((U.card:ℝ)+1)/((t:ℝ)*((groupCount p U:ℝ)+1)):=by
    calc
      _=q*s*((r:ℝ)+1)*subsetAvg U r (fun T=>1/((groupCount p T:ℝ)+1)):=by
        rw [←subsetAvg_mul];apply subsetAvg_congr;intros;ring
      _≤q*s*((r:ℝ)+1)*(((U.card:ℝ)+1)/(((groupCount p U:ℝ)+1)*((r:ℝ)+1))):=
        mul_le_mul_of_nonneg_left I (by positivity)
      _=_:=by dsimp [s];field_simp;ring
  have E2:q*(s*(r:ℝ))=q*(r:ℝ)/(t:ℝ):=by dsimp [s];ring
  have E3:s*(groupCount p U:ℝ)/(U.card:ℝ)=(groupCount p U:ℝ)/((t:ℝ)*(U.card:ℝ)):=by dsimp [s];ring
  rw [E2,E3] at L
  change _≤subsetAvg U r (groupGap q s r p)
  linarith only [L,E]

def tailHarmonic (n:ℕ):ℝ:=∑ j∈range n,1/((j:ℝ)+2)

theorem groupGap_sum_refined (U:Finset α)(p:α→Prop)[DecidablePred p]
    (q:ℝ)(q0:0≤q)(t:ℕ)(tp:0<t)(tm:t≤U.card):
    q*((U.card:ℝ)-((t:ℝ)-1)/2-((U.card:ℝ)+1)/((groupCount p U:ℝ)+1)-
      (((U.card:ℝ)+1)*((U.card:ℝ)+2))/(2*(t:ℝ)*(((groupCount p U:ℝ)+1)*((groupCount p U:ℝ)+2)))*tailHarmonic (U.card-t))-
      (groupCount p U:ℝ)/(t:ℝ)≤
      ∑ j∈range U.card,subsetAvg U (j+1) (groupGap q (1/(t:ℝ)) (j+1) p):=by
  let m:=U.card
  let a:ℝ:=groupCount p U
  have mp:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have tR:0<(t:ℝ):=by exact_mod_cast tp
  let P:ℝ:=q*((m:ℝ)+1)/((t:ℝ)*(a+1))
  let C:ℝ:=q*(((m:ℝ)+1)*((m:ℝ)+2))/(2*(t:ℝ)*((a+1)*(a+2)))
  let A:ℝ:=a/((t:ℝ)*(m:ℝ))
  have low:(∑ j∈range t,(q*((j:ℝ)+1)/(t:ℝ)-P-A))≤
      ∑ j∈range t,subsetAvg U (j+1) (groupGap q (1/(t:ℝ)) (j+1) p):=by
    apply sum_le_sum
    intro j hj
    have H:j+1≤t:=Nat.succ_le_of_lt (mem_range.mp hj)
    simpa only [P,A,a,m,Nat.cast_succ] using groupGap_avg_refined_low U p q q0 (j+1) t (by omega) H (H.trans tm)
  have high:(∑ j∈range (m-t),(q-C*(1/((j:ℝ)+2))-A))≤
      ∑ j∈range (m-t),subsetAvg U (t+j+1) (groupGap q (1/(t:ℝ)) (t+j+1) p):=by
    apply sum_le_sum
    intro j hj
    have H:=groupGap_avg_refined_high U p q q0 (t+j+1) t tp (by omega) (by have J:=mem_range.mp hj;omega)
    have E:q*(((m:ℝ)+1)*((m:ℝ)+2))/
        (2*(t:ℝ)*(((t+j+1:ℕ):ℝ)+1-(t:ℝ))*((a+1)*(a+2)))=C*(1/((j:ℝ)+2)):=by
      push_cast
      have J:(t:ℝ)+(j:ℝ)+1+1-(t:ℝ)=(j:ℝ)+2:=by ring
      rw [J]
      dsimp [C]
      rw [div_mul_div_comm]
      ring
    change q-_ - A≤_ at H
    rw [E] at H
    exact H
  have L:U.card=t+(m-t):=by dsimp [m];omega
  conv_rhs => rw [L,sum_range_add]
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,sum_const,nsmul_eq_mul,card_range] at low
  have E1:(∑ j∈range t,q*((j:ℝ)+1)/(t:ℝ))=q*((t:ℝ)+1)/2:=by
    calc
      _=(q/(t:ℝ))*(∑ j∈range t,((j:ℝ)+1)):=by rw [mul_sum];apply sum_congr rfl;intros;ring
      _=_:=by rw [sum_succ_cast];field_simp;ring
  rw [E1] at low
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,←mul_sum,sum_const,nsmul_eq_mul,card_range] at high
  have L2:(t:ℝ)+((m-t:ℕ):ℝ)=m:=by rw [Nat.cast_sub (by omega : t≤m)];ring
  have E2:(t:ℝ)*P=q*((m:ℝ)+1)/(a+1):=by dsimp [P];field_simp;ring
  have E3:(m:ℝ)*A=a/(t:ℝ):=by dsimp [A];field_simp;ring
  have E4:C*tailHarmonic (m-t)=q*(((m:ℝ)+1)*((m:ℝ)+2))/(2*(t:ℝ)*((a+1)*(a+2)))*tailHarmonic (m-t):=rfl
  change _≤_+_
  dsimp [m] at *
  rw [E2] at low
  change _-_ - (t:ℝ)*A≤_ at low
  change _-C*tailHarmonic (U.card-t)-((U.card-t:ℕ):ℝ)*A≤_ at high
  change q*(m-((t:ℝ)-1)/2-((m:ℝ)+1)/(a+1)-(((m:ℝ)+1)*((m:ℝ)+2))/(2*(t:ℝ)*((a+1)*(a+2)))*tailHarmonic (m-t))-a/(t:ℝ)≤_
  have Eq:
      (q*((t:ℝ)+1)/2-q*((U.card:ℝ)+1)/(a+1)-(t:ℝ)*A)+
      (((U.card-t:ℕ):ℝ)*q-C*tailHarmonic (U.card-t)-((U.card-t:ℕ):ℝ)*A)=
      q*((U.card:ℝ)-((t:ℝ)-1)/2-((U.card:ℝ)+1)/(a+1)-
        (((U.card:ℝ)+1)*((U.card:ℝ)+2))/(2*(t:ℝ)*((a+1)*(a+2)))*tailHarmonic (U.card-t))-a/(t:ℝ):=by
    calc
      _=q*((U.card:ℝ)-((t:ℝ)-1)/2)-q*((U.card:ℝ)+1)/(a+1)-C*tailHarmonic (U.card-t)-(U.card:ℝ)*A:=by rw [←L2];ring
      _=_:=by rw [E3,E4];ring
  have K:=add_le_add low high
  rw [Eq] at K
  exact K

#print axioms groupGap_avg_refined_low
#print axioms groupGap_sum_refined
end
end HeterogeneousSure
end OrderValue
