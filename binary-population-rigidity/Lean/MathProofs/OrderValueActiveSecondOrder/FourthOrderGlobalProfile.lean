import MathProofs.OrderValueActiveSecondOrder.FourthOrderErrorScaling
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- Finite normalized rank data extracted from an actual active panel.
Only the inequalities necessary for the fourth-order lower bound are
retained here; this is not a two-level restriction. -/
structure FourthGlobalProfile where
  m : ℕ
  t : ℕ
  inc : ℕ→ℝ
  V : ℕ→ℝ
  g : ℕ→ℝ
  p : ℝ
  Y : ℝ
  baseline : ℝ
  cap : ℝ
  P : ℝ
  R : ℝ
  price : ℝ

def FourthGlobalProfile.valid (Q:FourthGlobalProfile):Prop:=
  0<Q.m ∧ 0<Q.t ∧ Q.t≤Q.m ∧
  Q.p=Q.inc (Q.t-1) ∧ Monotone Q.inc ∧
  (∀ r≤Q.m,Q.V r=∑ j∈range r,Q.inc j) ∧
  (∀ r:ℕ,1≤r → r≤Q.m → Q.g r≤1 ∧ Q.g r≤Q.V r) ∧
  1≤Q.V Q.t ∧
  0<Q.p ∧ 0<Q.Y ∧ 0≤Q.baseline ∧ 0<Q.cap ∧ 0<Q.P ∧ Q.Y≤Q.P ∧
  Q.P≤Q.p ∧ Q.p-Q.P≤Q.baseline ∧
  (∀ j n:ℕ,0<j → j<Q.m → 0<n → 2*n≤Q.t →
    Q.P*(1-Q.Y/Q.P)^j-Q.baseline/(1+(Q.t:ℝ)*(Q.Y/Q.cap))-
      Q.P*((j:ℝ)*((j:ℝ)-1)/(2*(n:ℝ)^2)+(j:ℝ)^2/((Q.m:ℝ)-(j:ℝ)))≤Q.p-Q.inc (j-1)) ∧
  0<Q.R ∧
  (5/2)+(5/2)*Q.Y+(∑ j∈range Q.m,Q.V (j+1))/(((Q.m:ℝ)+1)*((Q.m:ℝ)+2))≤Q.R ∧
  0≤Q.price ∧ Q.price≤(Q.m:ℝ)*(∑ j∈range Q.m,Q.g (j+1))/(((Q.m:ℝ)+1)*((Q.m:ℝ)+2)*Q.R)

def FourthGlobalProfile.err (Q:FourthGlobalProfile)(k n:ℕ):ℝ:=
  (k:ℝ)*(Q.baseline/(1+(Q.t:ℝ)*(Q.Y/Q.cap))+
    Q.P*((k:ℝ)^2/(2*(n:ℝ)^2)+(k:ℝ)^2/((Q.m:ℝ)-(k:ℝ))))
def FourthGlobalProfile.L (Q:FourthGlobalProfile)(k:ℕ):ℝ:=
  Q.P*(1-Q.Y/Q.P)*(1-(1-Q.Y/Q.P)^k)/(Q.Y/Q.P)
def FourthGlobalProfile.Moment (Q:FourthGlobalProfile):ℝ:=
  Q.P*(1-Q.Y/Q.P)^2/(Q.Y/Q.P)^2

/-- Sharp finite upper bound for the full hidden rank sum. The window
error is paid once, rather than multiplied by the entire horizon. -/
theorem fourth_profile_gap_bound (Q:FourthGlobalProfile)(HQ:Q.valid)(k n:ℕ)
    (kt:k≤Q.t)(km:k<Q.m)(np:0<n)(nt:2*n≤Q.t)
    (A0:0≤1+Q.L k-Q.err k n):
    let A:=1+Q.L k-Q.err k n
    (∑ j∈range Q.m,Q.g (j+1))≤(Q.m:ℝ)-A^2/(2*Q.p)+A/2+Q.Moment:=by
  dsimp only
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
  have T:=rank_prefix_deficit_bound Q.inc Q.g Q.V f Q.p E Q.m Q.t k pp E0 kt tm tp
    (fun r rp rm=>(gc r rp rm).1) (fun r rp rm=>(gc r rp rm).2) veq cap f0 preB cross (by rw [LL];exact A0)
  dsimp only at T
  have MM:(∑ j∈range k,((∑ i∈range k,f i)-(∑ i∈range (j+1),f i)))≤Q.Moment:=M
  rw [LL] at T MM
  change _≤(Q.m:ℝ)-A^2/(2*Q.p)+A/2+Q.Moment
  have E1:1+(Q.L k-E)=A:=by dsimp [A];ring
  rw [E1] at T
  exact T.trans (add_le_add_left MM _)

theorem fourth_profile_rev_bound (Q:FourthGlobalProfile)(HQ:Q.valid):
    ((Q.m:ℝ)+1)*((Q.m:ℝ)+2)*(5/2+(5/2)*Q.Y)+
      (Q.m:ℝ)*((Q.m:ℝ)+1)*Q.p/2-(Q.m:ℝ)*(Q.p*Q.t-1)≤
      ((Q.m:ℝ)+1)*((Q.m:ℝ)+2)*Q.R:=by
  obtain ⟨mp,tp,tm,peq,mono,veq,gc,cross,pp,Yp,b0,capP,Pp,YP,Ple,Pdiff,rank,Rp,Rlow,price0,priceU⟩:=HQ
  have V:=rank_revealed_lower Q.inc Q.V Q.m Q.t tm tp mono veq cross
  dsimp only at V
  rw [←peq] at V
  let N:ℝ:=((Q.m:ℝ)+1)*((Q.m:ℝ)+2)
  have Np:0<N:=by dsimp [N];positivity
  have H:=mul_le_mul_of_nonneg_right Rlow Np.le
  change (5/2+5/2*Q.Y+(∑ j∈range Q.m,Q.V (j+1))/N)*N≤Q.R*N at H
  have E:(5/2+5/2*Q.Y+(∑ j∈range Q.m,Q.V (j+1))/N)*N=N*(5/2+5/2*Q.Y)+(∑ j∈range Q.m,Q.V (j+1)):=by field_simp [Np.ne'];ring
  rw [E] at H
  change N*(5/2+5/2*Q.Y)+(Q.m:ℝ)*((Q.m:ℝ)+1)*Q.p/2-(Q.m:ℝ)*(Q.p*Q.t-1)≤N*Q.R
  linarith only [V,H,show Q.R*N=N*Q.R by ring]

#print axioms fourth_profile_gap_bound
#print axioms fourth_profile_rev_bound
end
end HeterogeneousSure
end OrderValue
