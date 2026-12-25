import MathProofs.OrderValueSureSymmetry.GroupClipTotal
import MathProofs.OrderValueSureSymmetry.GroupExactLowSum
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α]

/-- Exact supply of subset increments, without clipping, across the
whole rank range. The denominator t is the sure-amount parameter,
not the number of ranks. -/
theorem group_unclipped_total (U:Finset α)(p:α→Prop)[DecidablePred p]
    (q:ℝ)(t:ℕ)(tp:0<t)(tm:t≤U.card):
    let m:ℝ:=U.card
    let a:ℝ:=groupCount p U
    let l:ℕ:=(U.filter (fun i=>¬p i)).card
    (∑ j∈range U.card,subsetAvg U (j+1) (fun T=>(((j:ℝ)+2)*q*(1/(t:ℝ))*(groupCount p T:ℝ))/((groupCount p T:ℝ)+1)))=
      q*m*(m+3)/(2*(t:ℝ))-q*m*(m+1)/((t:ℝ)*(a+1))+
      q*(m+1)/((t:ℝ)*(a+1))*(∑ j∈range U.card,noHitLow l (U.card+1) (j+2)):=by
  dsimp only
  let m:ℝ:=U.card
  let a:ℝ:=groupCount p U
  let l:ℕ:=(U.filter (fun i=>¬p i)).card
  have mp:0<m:=by dsimp [m];exact_mod_cast (show 0<U.card by omega)
  have tpR:0<(t:ℝ):=by exact_mod_cast tp
  have H:=group_low_unclipped_exact U p (q*m/(t:ℝ)) U.card (by omega) le_rfl
  dsimp only at H
  have E:(∑ j∈range U.card,subsetAvg U (j+1) (fun T=>(((j:ℝ)+2)*q*(1/(t:ℝ))*(groupCount p T:ℝ))/((groupCount p T:ℝ)+1)))=
    ∑ j∈range U.card,subsetAvg U (j+1) (fun T=>(((j:ℝ)+2)*(q*m/(t:ℝ))*(groupCount p T:ℝ))/(U.card*(groupCount p T+1))):=by
    apply sum_congr rfl
    intro j hj
    apply subsetAvg_congr
    intro T ht
    change _ = _ / _
    push_cast
    dsimp [m]
    field_simp [show (U.card:ℝ)≠0 by exact_mod_cast (show U.card≠0 by omega),tpR.ne']
    <;> ring
  rw [E,H]
  change q*m/(t:ℝ)*(m+3)/2-q*m/(t:ℝ)*(m+1)/(a+1)+
    (q*m/(t:ℝ))*(m+1)/(m*(a+1))*_ = _
  field_simp [mp.ne',tpR.ne'] <;> ring

/-- Exact identity: sum of the low unclipped baseline and the high
cap baseline, minus the two actual clipping corrections. -/
theorem group_gap_exact_clipping (U:Finset α)(p:α→Prop)[DecidablePred p]
    (q:ℝ)(t:ℕ)(tp:0<t)(tm:t≤U.card):
    let m:ℝ:=U.card
    let a:ℝ:=groupCount p U
    let l:ℕ:=(U.filter (fun i=>¬p i)).card
    (∑ j∈range U.card,subsetAvg U (j+1) (groupGap q (1/(t:ℝ)) (j+1) p))=
      q*((t:ℝ)+3)/2-q*(m+1)/(a+1)+
      q*(m+1)/((t:ℝ)*(a+1))*(∑ j∈range t,noHitLow l (U.card+1) (j+2))+
      (m-t)*(q-a/((t:ℝ)*m))-
      (∑ j∈range t,lowClip U p q (j+1) t)-
      (∑ j∈range (U.card-t),highClip U p q (t+j+1) t):=by
  dsimp only
  let m:ℝ:=U.card
  let a:ℝ:=groupCount p U
  let l:ℕ:=(U.filter (fun i=>¬p i)).card
  let V (j:ℕ):ℝ:=subsetAvg U (j+1) (fun T=>(((j:ℝ)+2)*q*(groupCount p T:ℝ))/(t*(groupCount p T+1)))
  have L(j:ℕ)(hj:j∈range t):subsetAvg U (j+1) (groupGap q (1/(t:ℝ)) (j+1) p)=V j-lowClip U p q (j+1) t:=by
    unfold lowClip V
    rw [subsetAvg_sub]
    have E:subsetAvg U (j+1) (fun T=>((j:ℝ)+2)*q*(groupCount p T:ℝ)/(t*(groupCount p T+1)))=
      subsetAvg U (j+1) (fun T=>(((j+1:ℕ):ℝ)+1)*q*(1/(t:ℝ))*(groupCount p T:ℝ)/((groupCount p T:ℝ)+1)):=by
      apply subsetAvg_congr
      intro T h
      push_cast
      rw [div_mul_eq_div_div]
      ring
    rw [E];ring
  have H(j:ℕ)(hj:j∈range (U.card-t)):
      subsetAvg U (t+j+1) (groupGap q (1/(t:ℝ)) (t+j+1) p)=
      q-a/((t:ℝ)*m)-highClip U p q (t+j+1) t:=by
    have jlt:=mem_range.mp hj
    have hr:t+j+1≤U.card:=by omega
    unfold highClip
    rw [subsetAvg_sub,subsetAvg_sub,subsetAvg_const U (t+j+1) hr]
    have E:subsetAvg U (t+j+1) (fun T=>1/(t:ℝ)*(groupCount p T:ℝ)/((t+j+1:ℕ):ℝ))=a/((t:ℝ)*m):=by
      calc
        _=subsetAvg U (t+j+1) (fun T=>1/(t:ℝ)*((groupCount p T:ℝ)/((t+j+1:ℕ):ℝ))):=by apply subsetAvg_congr;intros;ring
        _=_:=by rw [subsetAvg_mul,group_count_mean U p (t+j+1) hr (by omega)];dsimp [a,m];ring
    rw [E];ring
  conv_lhs=>rw [show U.card=t+(U.card-t) by omega,sum_range_add]
  rw [sum_congr rfl L,sum_congr rfl H,sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,Nat.cast_sub tm]
  have E:=group_low_unclipped_exact U p q t tp tm
  dsimp only at E
  change (∑ j∈range t,V j)=_ at E
  rw [E]
  ring

#print axioms group_unclipped_total
#print axioms group_gap_exact_clipping
end
end HeterogeneousSure
end OrderValue
