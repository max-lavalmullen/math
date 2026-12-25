import MathProofs.OrderValueActiveSecondOrder.FourthOrderRankAmplification
import MathProofs.OrderValueActiveSecondOrder.FourthOrderDeficitMonotone
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000
theorem fourth_profile_gap_amplification (Q:FourthGlobalProfile)(HQ:Q.valid)(r0 r1:ℕ)
    (kr:Q.k≤r0)(rr:r0≤r1)(rt:r1≤Q.t)(kp:0<Q.k)(km:Q.k<Q.m)(np:0<Q.n)(nt:2*Q.n≤Q.t)
    (A0:0≤1+Q.L Q.k-Q.err Q.k Q.n)
    (plat:Q.p*(r1:ℝ)≤1+Q.L Q.k-Q.err Q.k Q.n):
    let S:=Q.L Q.k-Q.err Q.k Q.n
    0≤Q.DeltaRank Q.k-S ∧
    ((r1-r0:ℕ):ℝ)*(Q.DeltaRank r0-S)≤Q.gapSlack ∧
    (∀ j<Q.k, |Q.p-Q.inc j-Q.P*(1-Q.ρ)^(j+1)|≤Q.DeltaRank Q.k-S+Q.err Q.k Q.n):=by
  dsimp only
  let k:=Q.k
  let n:=Q.n
  have kt:k≤Q.t:=kr.trans (rr.trans rt)
  obtain ⟨mp,tp,tm,peq,mono,veq,gc,cross,pp,Yp,b0,capP,Pp,YP,Ple,Pdiff,rank,Rp,Rlow,price0,priceU⟩:=HQ
  let ρ:=Q.Y/Q.P
  let f(i:ℕ):ℝ:=Q.P*(1-ρ)^(i+1)
  let E:=Q.err k n
  let A:=1+Q.L k-E
  have ρp:0<ρ:=div_pos Yp Pp
  have ρ1:ρ≤1:=(div_le_one Pp).mpr YP
  have f0:∀ j<k,0≤f j:=fun j _=>mul_nonneg Pp.le (pow_nonneg (sub_nonneg.mpr ρ1) _)
  have R0:0≤Q.baseline/(1+(Q.t:ℝ)*(Q.Y/Q.cap)):=by positivity
  have nR:0<(n:ℝ):=by exact_mod_cast np
  have den:0<(Q.m:ℝ)-(k:ℝ):=sub_pos.mpr (by exact_mod_cast km)
  let e1:=Q.baseline/(1+(Q.t:ℝ)*(Q.Y/Q.cap))+Q.P*((k:ℝ)^2/(2*(n:ℝ)^2)+(k:ℝ)^2/((Q.m:ℝ)-(k:ℝ)))
  have e10:0≤e1:=by dsimp [e1];positivity
  have E0:0≤E:=by dsimp [E,FourthGlobalProfile.err];positivity
  have step(j:ℕ)(jk:j<k):Q.inc j≤Q.p-f j+e1:=by
    have H:=rank (j+1) n (by omega) (by omega) np nt
    rw [show j+1-1=j by omega] at H
    have J:((j+1:ℕ):ℝ)≤k:=by exact_mod_cast (show j+1≤k by omega)
    have J0:0≤((j+1:ℕ):ℝ):=Nat.cast_nonneg _
    have K0:0≤(k:ℝ):=Nat.cast_nonneg _
    have K1:((j+1:ℕ):ℝ)*(((j+1:ℕ):ℝ)-1)≤(k:ℝ)^2:=by
      nlinarith only [mul_le_mul J J J0 K0,J0]
    have K2:((j+1:ℕ):ℝ)^2≤(k:ℝ)^2:=pow_le_pow_left₀ J0 J 2
    have S:((j+1:ℕ):ℝ)^2/((Q.m:ℝ)-((j+1:ℕ):ℝ))≤(k:ℝ)^2/((Q.m:ℝ)-(k:ℝ)):=by
      exact (div_le_div_of_nonneg_right K2 (by linarith)).trans (div_le_div_of_nonneg_left (sq_nonneg _) den (by linarith))
    have D:=div_le_div_of_nonneg_right K1 (show 0≤2*(n:ℝ)^2 by positivity)
    have F:=mul_le_mul_of_nonneg_left (add_le_add D S) Pp.le
    dsimp [e1,f,ρ]
    linarith only [H,F]
  have preB:∀ r≤k,(∑ j∈range r,Q.inc j)≤Q.p*r-(∑ j∈range r,f j)+E:=by
    intro r rk
    have H:(∑ j∈range r,Q.inc j)≤∑ j∈range r,(Q.p-f j+e1):=sum_le_sum fun j hj=>step j (by have :=mem_range.mp hj;omega)
    rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,sum_const,nsmul_eq_mul,card_range] at H
    have R: (r:ℝ)*e1≤(k:ℝ)*e1:=mul_le_mul_of_nonneg_right (by exact_mod_cast rk) e10
    have EE:E=(k:ℝ)*e1:=rfl
    linarith only [H,R,EE]
  have cap:∀ j<Q.t,Q.inc j≤Q.p:=by intro j hj;rw [peq];exact mono (by omega)
  have ⟨L,M⟩:=geometric_prefix_and_moment Q.P ρ Pp.le ρp ρ1 k
  have LL:(∑ j∈range k,f j)=Q.L k:=L
  have T:=rank_prefix_deficit_amplified Q.inc Q.g Q.V f Q.p E Q.m Q.t k pp E0 kt tm tp
    (fun r rp rm=>(gc r rp rm).1) (fun r rp rm=>(gc r rp rm).2) veq cap f0 preB
    r0 r1 kr rr rt (by rw [LL];exact plat) cross (by rw [LL];exact A0)
  dsimp only at T
  have MM:(∑ j∈range k,((∑ i∈range k,f i)-(∑ i∈range (j+1),f i)))≤Q.Moment:=M
  rw [LL] at T MM
  have B:((r1-r0:ℕ):ℝ)*(Q.DeltaRank r0-(Q.L k-E))≤Q.gapSlack:=by
    unfold FourthGlobalProfile.DeltaRank FourthGlobalProfile.gapSlack FourthGlobalProfile.gapEnvelope
    change _≤(Q.m:ℝ)-A^2/(2*Q.p)+A/2+Q.Moment-∑ j∈range Q.m,Q.g (j+1)
    have E1:1+(Q.L k-E)=A:=by dsimp [A];ring
    rw [E1] at T
    linarith only [T,MM]
  have C:0≤Q.DeltaRank k-(Q.L k-E):=by
    have H:=preB k le_rfl
    rw [LL,←veq k km.le] at H
    unfold FourthGlobalProfile.DeltaRank
    linarith only [H]
  have ek:e1≤E:=by
    have K:(1:ℝ)≤k:=by exact_mod_cast kp
    have EE:E=(k:ℝ)*e1:=rfl
    nlinarith only [EE,mul_le_mul_of_nonneg_right K e10]
  have D:(∑ j∈range k,(Q.p-Q.inc j-f j+e1))=Q.DeltaRank k-(Q.L k-E):=by
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,sum_const,nsmul_eq_mul,card_range,LL,←veq k km.le]
    unfold FourthGlobalProfile.DeltaRank
    have EE:E=(k:ℝ)*e1:=rfl
    rw [EE];ring
  refine ⟨C,B,?_⟩
  intro j jk
  have z0:∀ i∈range k,0≤Q.p-Q.inc i-f i+e1:=by intro i hi;linarith only [step i (mem_range.mp hi)]
  have U:(Q.p-Q.inc j-f j+e1)≤Q.DeltaRank k-(Q.L k-E):=by
    rw [←D]
    exact single_le_sum (fun i hi=>z0 i hi) (mem_range.mpr jk)
  have L:=z0 j (mem_range.mpr jk)
  change |Q.p-Q.inc j-f j|≤Q.DeltaRank k-(Q.L k-E)+E
  exact abs_le.mpr ⟨by linarith only [C,ek,L],by linarith only [U,e10,E0]⟩

#print axioms fourth_profile_gap_amplification
end
end HeterogeneousSure
end OrderValue
