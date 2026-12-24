import MathProofs.OrderValueSureSymmetry.GroupClipArea
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderRefinedLimit
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- All six contributions to the high-clipping error in the normalization
c=m^(-1/16), v=t*c^8, h=a*c^12, ν=N*c^5. The choice ε=c^2
makes the prefix error and omitted tail vanish together. -/
def fourthClipScaledError (c v h ν q:ℝ):ℝ:=
  ν*q/(v*h)*(c*(1+c^4/(v*h))+c/(4*v*h)+c^3/(v*h))+
  ν*h*c^7/v+(3/2)*(q*c^4/(v*h))+2*q*c^8/v+
  6*q*(1+c^16)*(1+2*c^16)*(1+3*c^16)*c/
    (v*(h+c^12)*(h+2*c^12)*(h+3*c^12)*(ν+c^5))

theorem fourth_clip_scaled_identity (c v h ν q:ℝ)
    (cp:0<c)(vp:0<v)(hp:0<h)(np:0<ν):
    let m:ℝ:=1/c^16
    let t:ℝ:=v/c^8
    let a:ℝ:=h/c^12
    let N:ℝ:=ν/c^5
    let S:ℝ:=q*m/(t*a)
    let η:ℝ:=m/(a*t)
    let C:ℝ:=6*q*(m+1)*(m+2)*(m+3)/(t*(a+1)*(a+2)*(a+3))
    N*(S*(c^2*(1+η)+η/(4*c^2)+η)+a/(t*m))+(3/2)*S+2*q/t+C/(N+1)=
      fourthClipScaledError c v h ν q:=by
  dsimp only
  unfold fourthClipScaledError
  have E1:q*(1/c^16)/(v/c^8*(h/c^12))=q*c^4/(v*h):=by field_simp [cp.ne',vp.ne',hp.ne'] <;> ring
  have E2:1/c^16/(h/c^12*(v/c^8))=c^4/(v*h):=by field_simp [cp.ne',vp.ne',hp.ne'] <;> ring
  have E3:h/c^12/(v/c^8*(1/c^16))=h*c^12/v:=by field_simp [cp.ne',vp.ne'] <;> ring
  rw [E1,E2,E3]
  have F:ν/c^5*(q*c^4/(v*h)*(c^2*(1+c^4/(v*h))+c^4/(v*h)/(4*c^2)+c^4/(v*h))+h*c^12/v)=
      ν*q/(v*h)*(c*(1+c^4/(v*h))+c/(4*v*h)+c^3/(v*h))+ν*h*c^7/v:=by
    field_simp [cp.ne',vp.ne',hp.ne'] <;> ring
  rw [F]
  have R:2*q/(v/c^8)=2*q*c^8/v:=by field_simp [cp.ne',vp.ne'] <;> ring
  rw [R]
  have K:6*q*(1/c^16+1)*(1/c^16+2)*(1/c^16+3)/(v/c^8*(h/c^12+1)*(h/c^12+2)*(h/c^12+3))/(ν/c^5+1)=
    6*q*(1+c^16)*(1+2*c^16)*(1+3*c^16)*c/(v*(h+c^12)*(h+2*c^12)*(h+3*c^12)*(ν+c^5)):=by
    have H1:1/c^16+1=(1+c^16)/c^16:=by field_simp [cp.ne']
    have H2:1/c^16+2=(1+2*c^16)/c^16:=by field_simp [cp.ne']
    have H3:1/c^16+3=(1+3*c^16)/c^16:=by field_simp [cp.ne']
    have J1:h/c^12+1=(h+c^12)/c^12:=by field_simp [cp.ne']
    have J2:h/c^12+2=(h+2*c^12)/c^12:=by field_simp [cp.ne']
    have J3:h/c^12+3=(h+3*c^12)/c^12:=by field_simp [cp.ne']
    have L:ν/c^5+1=(ν+c^5)/c^5:=by field_simp [cp.ne']
    rw [H1,H2,H3,J1,J2,J3,L]
    field_simp [cp.ne',vp.ne',show h+c^12≠0 by positivity,show h+2*c^12≠0 by positivity,show h+3*c^12≠0 by positivity,show ν+c^5≠0 by positivity] <;> ring
  rw [K]

theorem fourth_clip_scaled_limit {ι:Type*}{l:Filter ι}(c v h ν q:ι→ℝ)
    (b α:ℝ)(bp:0<b)(ap:0<α)
    (C:Tendsto c l (𝓝 0))(V:Tendsto v l (𝓝 b))(H:Tendsto h l (𝓝 α))
    (N:Tendsto ν l (𝓝 1))(Q:Tendsto q l (𝓝 1)):
    Tendsto (fun n=>fourthClipScaledError (c n) (v n) (h n) (ν n) (q n)) l (𝓝 0):=by
  have A:ContinuousAt (fun x:ℝ×ℝ×ℝ×ℝ×ℝ=>fourthClipScaledError x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (0,b,α,1,1):=by
    unfold fourthClipScaledError
    fun_prop (disch:=norm_num [bp.ne',ap.ne'])
  have T:=C.prodMk_nhds (V.prodMk_nhds (H.prodMk_nhds (N.prodMk_nhds Q)))
  have L:=A.tendsto.comp T
  simpa [fourthClipScaledError] using L

#print axioms fourth_clip_scaled_identity
#print axioms fourth_clip_scaled_limit
end
end HeterogeneousSure
end OrderValue
