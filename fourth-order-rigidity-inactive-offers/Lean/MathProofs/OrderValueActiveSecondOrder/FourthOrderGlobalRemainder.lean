import MathProofs.OrderValueActiveSecondOrder.FourthOrderGlobalScalar
import MathProofs.OrderValueActiveSecondOrder.FourthOrderCenteredRank
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

def fourthGlobalG4 (u v h s Q:ℝ):ℝ:=
  3/2-s-1/(2*v*h^2)-u*(s-1)/(v*h)-u^2*(s-1)^2/(2*v)+u/(2*v*h)+u^2*(s-1)/(2*v)+Q

def fourthGlobalD4 (u v h τ:ℝ):ℝ:=
  15/2+(15/2)*h*u^3/v+2*u^4*(5/2+(5/2)*h*u^3/v)+u^2/(2*v)-τ

/-- Exact expansion of the sharp discrete triangle upper bound using
the full early-rank deficit (rather than a crossing chord). -/
theorem fourth_global_gap_identity (u v h s Q:ℝ)(up:0<u)(vp:0<v)(hp:0<h):
    let p:=u^2/v
    let m:=1/u^4
    let A:=1+u/(v*h)+u^2/v*(s-1)
    u^4*(m-A^2/(2*p)+A/2+Q)=1-v*u^2/2-u^3/h+fourthGlobalG4 u v h s Q*u^4:=by
  dsimp only [fourthGlobalG4]
  field_simp [up.ne',vp.ne',hp.ne'] <;> ring

/-- Exact expansion of the denominator lower bound after retaining the
normalized mean surplus in the base. -/
theorem fourth_global_den_identity (u v h τ:ℝ)(up:0<u)(vp:0<v):
    let p:=u^2/v
    let m:=1/u^4
    ((m+1)*(m+2)/m^2)*(5/2+(5/2)*h*u^3/v)+p*(m+1)/(2*m)-τ/m =
      5/2+u^2/(2*v)+(5/2)*h/v*u^3+fourthGlobalD4 u v h τ*u^4:=by
  dsimp only [fourthGlobalD4]
  field_simp [up.ne',vp.ne'] <;> ring

theorem fourthGlobalG4_limit (u v h s Q:ℕ→ℝ)(b α:ℝ)(bp:0<b)(ap:0<α)
    (U:Tendsto u atTop (𝓝 0))(V:Tendsto v atTop (𝓝 b))(H:Tendsto h atTop (𝓝 α))
    (S:Tendsto s atTop (𝓝 0))(Qlim:Tendsto Q atTop (𝓝 (1/(b*α^2)))):
    Tendsto (fun n=>fourthGlobalG4 (u n) (v n) (h n) (s n) (Q n)) atTop (𝓝 (3/2+1/(2*b*α^2))):=by
  have C:ContinuousAt (fun x:ℝ×ℝ×ℝ×ℝ×ℝ=>fourthGlobalG4 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (0,b,α,0,1/(b*α^2)):=by
    unfold fourthGlobalG4
    fun_prop (disch:=norm_num [bp.ne',ap.ne'])
  have Z:=C.tendsto.comp (U.prodMk_nhds (V.prodMk_nhds (H.prodMk_nhds (S.prodMk_nhds Qlim))))
  convert Z using 1
  simp [fourthGlobalG4]
  field_simp [bp.ne',ap.ne'] <;> ring

theorem fourthGlobalD4_limit (u v h τ:ℕ→ℝ)(b α:ℝ)(bp:0<b)
    (U:Tendsto u atTop (𝓝 0))(V:Tendsto v atTop (𝓝 b))(H:Tendsto h atTop (𝓝 α))
    (T:Tendsto τ atTop (𝓝 0)):
    Tendsto (fun n=>fourthGlobalD4 (u n) (v n) (h n) (τ n)) atTop (𝓝 (15/2)):=by
  have C:ContinuousAt (fun x:ℝ×ℝ×ℝ×ℝ=>fourthGlobalD4 x.1 x.2.1 x.2.2.1 x.2.2.2) (0,b,α,0):=by
    unfold fourthGlobalD4
    fun_prop (disch:=norm_num [bp.ne'])
  simpa [fourthGlobalD4] using C.tendsto.comp (U.prodMk_nhds (V.prodMk_nhds (H.prodMk_nhds T)))

#print axioms fourth_global_gap_identity
#print axioms fourth_global_den_identity
#print axioms fourthGlobalG4_limit
#print axioms fourthGlobalD4_limit
end
end HeterogeneousSure
end OrderValue
