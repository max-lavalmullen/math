import MathProofs.OrderValueSureSymmetry.GroupLowClip
import MathProofs.OrderValueSureSymmetry.GroupUniformClip
import MathProofs.OrderValueSureSymmetry.GroupTriangularClip
import MathProofs.OrderValueSureSymmetry.GroupClippedRankError
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α]

def lowClip (U:Finset α)(p:α→Prop)[DecidablePred p](q:ℝ)(r t:ℕ):ℝ:=
  subsetAvg U r (fun T=>((r:ℝ)+1)*q*(1/(t:ℝ))*(groupCount p T:ℝ)/((groupCount p T:ℝ)+1)-
      groupGap q (1/(t:ℝ)) r p T)

def highClip (U:Finset α)(p:α→Prop)[DecidablePred p](q:ℝ)(r t:ℕ):ℝ:=
  subsetAvg U r (fun T=>q-(1/(t:ℝ))*(groupCount p T:ℝ)/(r:ℝ)-
      groupGap q (1/(t:ℝ)) r p T)

theorem lowClip_nonneg (U:Finset α)(p:α→Prop)[DecidablePred p](q:ℝ)(r t:ℕ)(hr:r≤U.card):
    0≤lowClip U p q r t:=by
  unfold lowClip
  have H:=subsetAvg_mono U r (fun _=>0) (fun T=>((r:ℝ)+1)*q*(1/(t:ℝ))*(groupCount p T:ℝ)/((groupCount p T:ℝ)+1)-
      groupGap q (1/(t:ℝ)) r p T) (by intro T h;unfold groupGap;exact sub_nonneg.mpr (min_le_left _ _))
  rwa [subsetAvg_const U r hr] at H

theorem highClip_nonneg (U:Finset α)(p:α→Prop)[DecidablePred p](q:ℝ)(r t:ℕ)(hr:r≤U.card):
    0≤highClip U p q r t:=by
  unfold highClip
  have H:=subsetAvg_mono U r (fun _=>0) (fun T=>q-(1/(t:ℝ))*(groupCount p T:ℝ)/(r:ℝ)-
      groupGap q (1/(t:ℝ)) r p T) (by intro T h;unfold groupGap;exact sub_nonneg.mpr (min_le_right _ _))
  rwa [subsetAvg_const U r hr] at H

theorem lowClip_sum (U:Finset α)(p:α→Prop)[DecidablePred p](q:ℝ)(q0:0≤q)(t:ℕ)(tp:0<t)(tm:t≤U.card):
    0≤∑ j∈range t,lowClip U p q (j+1) t ∧
    (∑ j∈range t,lowClip U p q (j+1) t)≤q/(t:ℝ)+(groupCount p U:ℝ)/(U.card:ℝ):=by
  have H(j:ℕ)(hj:j∈range t):lowClip U p q (j+1) t≤
      (if j+1=t then q/(t:ℝ) else 0)+(groupCount p U:ℝ)/((t:ℝ)*(U.card:ℝ)):=by
    have jlt:=mem_range.mp hj
    exact low_clip_avg U p q q0 (j+1) t (by omega) (by omega) (by omega)
  refine ⟨sum_nonneg (fun j hj=>lowClip_nonneg U p q (j+1) t (by have :=mem_range.mp hj;omega)),?_⟩
  have Q:=sum_le_sum H
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range] at Q
  have E:(∑ j∈range t,if j+1=t then q/(t:ℝ) else 0)=q/(t:ℝ):=by
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero tp.ne'
    rw [sum_range_succ,if_pos rfl]
    have Z:(∑ j∈range n,if j+1=n+1 then q/((n+1:ℕ):ℝ) else 0)=0:=by
      apply sum_eq_zero
      intro j hj
      rw [if_neg (by have :=mem_range.mp hj;omega)]
    rw [Z,zero_add]
  rw [E] at Q
  have F:(t:ℝ)*((groupCount p U:ℝ)/((t:ℝ)*(U.card:ℝ)))=(groupCount p U:ℝ)/(U.card:ℝ):=by
    have T:(t:ℝ)≠0:=by exact_mod_cast tp.ne'
    have U0:(U.card:ℝ)≠0:=by exact_mod_cast (show U.card≠0 by omega)
    field_simp [T,U0] <;> ring
  rwa [F] at Q

theorem highClip_cubic (U:Finset α)(p:α→Prop)[DecidablePred p](q:ℝ)(q0:0≤q)(r t:ℕ)(tp:0<t)(tr:t≤r)(hr:r≤U.card):
    highClip U p q r t≤
      6*q*(((U.card:ℝ)+1)*((U.card:ℝ)+2)*((U.card:ℝ)+3))/
      ((t:ℝ)*((r:ℝ)+1-t)^2*(((groupCount p U:ℝ)+1)*((groupCount p U:ℝ)+2)*((groupCount p U:ℝ)+3))):=by
  have L:=groupGap_avg_cubic_high U p q q0 r t tp tr hr
  have rp:0<r:=by omega
  unfold highClip
  rw [subsetAvg_sub,subsetAvg_sub,subsetAvg_const U r hr]
  have E:subsetAvg U r (fun T=>1/(t:ℝ)*(groupCount p T:ℝ)/(r:ℝ))=
      (groupCount p U:ℝ)/((t:ℝ)*(U.card:ℝ)):=by
    calc
      _=subsetAvg U r (fun T=>1/(t:ℝ)*((groupCount p T:ℝ)/(r:ℝ))):=by apply subsetAvg_congr;intros;ring
      _=_:=by rw [subsetAvg_mul,group_count_mean U p r hr rp];ring
  rw [E]
  linarith only [L]

/-- Independently of the total rank count, the omitted high clipping
tail has the explicit inverse-square bound. -/
theorem highClip_tail (U:Finset α)(p:α→Prop)[DecidablePred p](q:ℝ)(q0:0≤q)(t N M:ℕ)
    (tp:0<t)(hm:t+N+M≤U.card):
    let C:ℝ:=6*q*(((U.card:ℝ)+1)*((U.card:ℝ)+2)*((U.card:ℝ)+3))/
      ((t:ℝ)*(((groupCount p U:ℝ)+1)*((groupCount p U:ℝ)+2)*((groupCount p U:ℝ)+3)))
    0≤∑ j∈range M,highClip U p q (t+N+j+1) t ∧
    (∑ j∈range M,highClip U p q (t+N+j+1) t)≤C/((N:ℝ)+1):=by
  dsimp only
  let C:ℝ:=6*q*(((U.card:ℝ)+1)*((U.card:ℝ)+2)*((U.card:ℝ)+3))/
      ((t:ℝ)*(((groupCount p U:ℝ)+1)*((groupCount p U:ℝ)+2)*((groupCount p U:ℝ)+3)))
  have C0:0≤C:=by dsimp [C];positivity
  refine ⟨sum_nonneg (fun j hj=>highClip_nonneg U p q (t+N+j+1) t (by have :=mem_range.mp hj;omega)),?_⟩
  calc
    _≤∑ j∈range M,C/((N:ℝ)+(j:ℝ)+2)^2:=by
      apply sum_le_sum
      intro j hj
      have J:=mem_range.mp hj
      have H:=highClip_cubic U p q q0 (t+N+j+1) t tp (by omega) (by omega)
      apply H.trans_eq
      dsimp [C]
      rw [show ((t+N+j+1:ℕ):ℝ)+1-t=(N:ℝ)+(j:ℝ)+2 by push_cast;ring]
      rw [div_div]
      congr 1
      ring
    _=C*(∑ j∈range M,1/((N:ℝ)+(j:ℝ)+2)^2):=by rw [mul_sum];apply sum_congr rfl;intros;ring
    _≤C*(1/((N:ℝ)+1)):=mul_le_mul_of_nonneg_left (inverse_square_rank_tail N M) C0
    _=_:=by ring

#print axioms lowClip_sum
#print axioms highClip_cubic
#print axioms highClip_tail
end
end HeterogeneousSure
end OrderValue
