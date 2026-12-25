import MathProofs.OrderValueSureSymmetry.GroupClipTotal
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α]

/-- Every mesoscopic prefix has a quantitative replacement by the
deterministic triangular profile, uniform in the rank. -/
theorem highClip_prefix_error (U:Finset α)(p:α→Prop)[DecidablePred p]
    (q:ℝ)(q0:0≤q)(t N:ℕ)(tp:0<t)(hm:t+N≤U.card)(ap:0<groupCount p U)
    (ε:ℝ)(ep:0<ε):
    let S:ℝ:=q*(U.card:ℝ)/((t:ℝ)*(groupCount p U:ℝ))
    let η:ℝ:=(U.card:ℝ)/((groupCount p U:ℝ)*(t:ℝ))
    |(∑ j∈range N,highClip U p q (t+j+1) t)-
      (∑ j∈range N,max 0 (S-q*((j:ℝ)+2)/(t:ℝ)))|≤
      (N:ℝ)*(S*(ε*(1+η)+η/(4*ε)+η)+(groupCount p U:ℝ)/((t:ℝ)*(U.card:ℝ))):=by
  dsimp only
  let S:ℝ:=q*(U.card:ℝ)/((t:ℝ)*(groupCount p U:ℝ))
  let η:ℝ:=(U.card:ℝ)/((groupCount p U:ℝ)*(t:ℝ))
  let E:ℝ:=S*(ε*(1+η)+η/(4*ε)+η)+(groupCount p U:ℝ)/((t:ℝ)*(U.card:ℝ))
  have H(j:ℕ)(hj:j∈range N):
      |highClip U p q (t+j+1) t-max 0 (S-q*((j:ℝ)+2)/(t:ℝ))|≤E:=by
    have jlt:=mem_range.mp hj
    have L:=high_clip_uniform_error U p q q0 (t+j+1) t tp (by omega) (by omega) ap ε ep
    dsimp only at L
    change |highClip U p q (t+j+1) t-max 0 (S-q*(((t+j+1:ℕ):ℝ)+1-t)/(t:ℝ))|≤E at L
    have J:((t+j+1:ℕ):ℝ)+1-t=(j:ℝ)+2:=by push_cast;ring
    rwa [J] at L
  change _≤(N:ℝ)*E
  rw [←sum_sub_distrib]
  calc
    _≤∑ j∈range N,|highClip U p q (t+j+1) t-max 0 (S-q*((j:ℝ)+2)/(t:ℝ))|:=abs_sum_le_sum_abs _ _
    _≤∑ j∈range N,E:=sum_le_sum H
    _=_:=by simp [nsmul_eq_mul]

/-- Finite-panel high clipping error from the exact triangular area.
The bound separates discretization, reciprocal concentration, and the
summable tail, so its limit requires no distributional central limit theorem. -/
theorem highClip_area_error (U:Finset α)(p:α→Prop)[DecidablePred p]
    (q:ℝ)(qp:0<q)(t N M k:ℕ)(tp:0<t)(hm:t+N+M≤U.card)(ap:0<groupCount p U)
    (ε:ℝ)(ep:0<ε)(kn:k≤N)
    (lo:(q/(t:ℝ))*((k:ℝ)+1)≤q*(U.card:ℝ)/((t:ℝ)*(groupCount p U:ℝ)))
    (hi:q*(U.card:ℝ)/((t:ℝ)*(groupCount p U:ℝ))≤(q/(t:ℝ))*((k:ℝ)+2)):
    let S:ℝ:=q*(U.card:ℝ)/((t:ℝ)*(groupCount p U:ℝ))
    let η:ℝ:=(U.card:ℝ)/((groupCount p U:ℝ)*(t:ℝ))
    let D:ℝ:=q/(t:ℝ)
    let C:ℝ:=6*q*(((U.card:ℝ)+1)*((U.card:ℝ)+2)*((U.card:ℝ)+3))/
      ((t:ℝ)*(((groupCount p U:ℝ)+1)*((groupCount p U:ℝ)+2)*((groupCount p U:ℝ)+3)))
    |(∑ j∈range (N+M),highClip U p q (t+j+1) t)-S^2/(2*D)|≤
      (N:ℝ)*(S*(ε*(1+η)+η/(4*ε)+η)+(groupCount p U:ℝ)/((t:ℝ)*(U.card:ℝ)))+
      (3/2:ℝ)*S+2*D+C/((N:ℝ)+1):=by
  dsimp only
  let S:ℝ:=q*(U.card:ℝ)/((t:ℝ)*(groupCount p U:ℝ))
  let η:ℝ:=(U.card:ℝ)/((groupCount p U:ℝ)*(t:ℝ))
  let D:ℝ:=q/(t:ℝ)
  let C:ℝ:=6*q*(((U.card:ℝ)+1)*((U.card:ℝ)+2)*((U.card:ℝ)+3))/
      ((t:ℝ)*(((groupCount p U:ℝ)+1)*((groupCount p U:ℝ)+2)*((groupCount p U:ℝ)+3)))
  let E:ℝ:=S*(ε*(1+η)+η/(4*ε)+η)+(groupCount p U:ℝ)/((t:ℝ)*(U.card:ℝ))
  let P:ℝ:=∑ j∈range N,highClip U p q (t+j+1) t
  let T:ℝ:=∑ j∈range M,highClip U p q (t+N+j+1) t
  let R:ℝ:=∑ j∈range N,max 0 (S-D*((j:ℝ)+2))
  have Dp:0<D:=by dsimp [D];positivity
  have B:=highClip_prefix_error U p q qp.le t N tp (by omega) ap ε ep
  dsimp only at B
  have Eq:(∑ j∈range N,max 0 (S-q*((j:ℝ)+2)/(t:ℝ)))=R:=by
    dsimp [R,D];apply sum_congr rfl;intro j hj;congr 1;ring
  change |P-(∑ j∈range N,max 0 (S-q*((j:ℝ)+2)/(t:ℝ)))|≤(N:ℝ)*E at B
  rw [Eq] at B
  have J:=triangular_clip_area_error S D Dp k N kn lo hi
  change 0≤S^2/(2*D)-R ∧ S^2/(2*D)-R≤(3/2:ℝ)*S+2*D at J
  have K:=highClip_tail U p q qp.le t N M tp hm
  change 0≤T ∧ T≤C/((N:ℝ)+1) at K
  rw [sum_range_add]
  have F:(∑ j∈range M,highClip U p q (t+(N+j)+1) t)=T:=by
    dsimp [T];apply sum_congr rfl;intro j hj;congr 2;omega
  rw [F]
  change |P+T-S^2/(2*D)|≤(N:ℝ)*E+(3/2:ℝ)*S+2*D+C/((N:ℝ)+1)
  have HB:=abs_le.mp B
  exact abs_le.mpr ⟨by linarith only [HB.1,J.1,J.2,K.1,K.2],by linarith only [HB.2,J.1,J.2,K.1,K.2]⟩

#print axioms highClip_prefix_error
#print axioms highClip_area_error
end
end HeterogeneousSure
end OrderValue
