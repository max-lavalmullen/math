import MathProofs.OrderValueActiveSecondOrder.FourthOrderExactExpansion
import MathProofs.OrderValueActiveSecondOrder.FourthOrderClipScaling
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

def fourthMissNormalized (u h J:ℝ):ℝ:=
  (1+2*u^4)/(h+2*u^3)*(1-J)-u*(1+(1-h*u)/(1+u^4))

def fourthGapRemainder (u v h L K:ℝ):ℝ:=
  let q:=1-u^8
  (-u^4)+v*u^6/2+3*q/2+
    (u^2+h*(-u^3+u^7+u^11))/(h*(h+u^3))+
    q*(1+u^4)*L/(v*(h+u^3))+h*u-K

def fourthRevRemainder (u v h L:ℝ):ℝ:=
  let q:=1-u^8
  let D0:ℝ:=(1+u^4)*(1+2*u^4)
  (-2*u^4)+u^12/2-(3*u^6+3*u^10)/(2*v*D0)-
    q*(1+u^4)*u/(v*(h+u^3)*D0)+q*(1+u^4)*L*u^4/(v*(h+u^3)*D0)

theorem fourth_miss_normalized_identity (u h J:ℝ)(up:0<u)(hp:0<h):
    let m:ℝ:=1/u^4
    let a:ℝ:=h/u^3
    u*((m+2)/(a+2)*(1-J)-1-(m-a)/(m+1))=fourthMissNormalized u h J:=by
  dsimp only [fourthMissNormalized]
  have E:(1/u^4+2)/(h/u^3+2)= (1+2*u^4)/(u*(h+2*u^3)):=by
    field_simp [up.ne',show h+2*u^3≠0 by positivity] <;> ring
  have F:(1/u^4-h/u^3)/(1/u^4+1)=(1-h*u)/(1+u^4):=by field_simp [up.ne',show 1+u^4≠0 by positivity] <;> ring
  rw [E,F]
  field_simp [up.ne',show h+2*u^3≠0 by positivity] <;> ring

/-- Exact expansion of the normalized gap, with the low-rank miss sum
and both clipping corrections kept intact. -/
theorem fourth_gap_rem_identity (u v h L K:ℝ)(up:0<u)(vp:0<v)(hp:0<h):
    let m:ℝ:=1/u^4
    let t:ℝ:=v/u^2
    let a:ℝ:=h/u^3
    let q:=1-u^8
    let g:=q*(t+3)/2-q*(m+1)/(a+1)+q*(m+1)/(t*(a+1))*(L/u)+(m-t)*(q-a/(t*m))-K
    u^4*g=1-v*u^2/2-(1/h+h/v)*u^3+fourthGapRemainder u v h L K*u^4:=by
  dsimp only [fourthGapRemainder]
  have E:(1/u^4+1)/(h/u^3+1)=(1+u^4)/(u*(h+u^3)):=by field_simp [up.ne',show h+u^3≠0 by positivity] <;> ring
  have F:(1/u^4+1)/(v/u^2*(h/u^3+1))=u*(1+u^4)/(v*(h+u^3)):=by field_simp [up.ne',vp.ne',show h+u^3≠0 by positivity] <;> ring
  have G:(h/u^3)/(v/u^2*(1/u^4))=h*u^3/v:=by field_simp [up.ne',vp.ne'] <;> ring
  rw [show (1-u^8)*(1/u^4+1)/(h/u^3+1)=(1-u^8)*((1/u^4+1)/(h/u^3+1)) by ring,E,
      show (1-u^8)*(1/u^4+1)/(v/u^2*(h/u^3+1))=(1-u^8)*((1/u^4+1)/(v/u^2*(h/u^3+1))) by ring,F,G]
  field_simp [up.ne',vp.ne',hp.ne',show h+u^3≠0 by positivity] <;> ring

/-- Exact expansion of the revealed value. The summation is the full,
unclipped increment supply; it is not the clipped gap. -/
theorem fourth_rev_rem_identity (u v h L:ℝ)(up:0<u)(vp:0<v)(hp:0<h):
    let m:ℝ:=1/u^4
    let t:ℝ:=v/u^2
    let a:ℝ:=h/u^3
    let q:=1-u^8
    let R:ℝ:=(1+q+1+q*(1+q))/2+
      (q*m*(m+3)/(2*t)-q*m*(m+1)/(t*(a+1))+q*(m+1)/(t*(a+1))*(L/u))/((m+1)*(m+2))
    R=5/2+u^2/(2*v)+fourthRevRemainder u v h L*u^4:=by
  dsimp only [fourthRevRemainder]
  have E:(1/u^4+1)*(1/u^4+2)=(1+u^4)*(1+2*u^4)/u^8:=by field_simp [up.ne'] <;> ring
  have F:(1/u^4+1)/(v/u^2*(h/u^3+1))=u*(1+u^4)/(v*(h+u^3)):=by field_simp [up.ne',vp.ne',show h+u^3≠0 by positivity] <;> ring
  rw [E,
      show (1-u^8)*(1/u^4+1)/(v/u^2*(h/u^3+1))=(1-u^8)*((1/u^4+1)/(v/u^2*(h/u^3+1))) by ring,F]
  field_simp [up.ne',vp.ne',show h+u^3≠0 by positivity,show 1+u^4≠0 by positivity,show 1+2*u^4≠0 by positivity] <;> ring

theorem fourth_miss_normalized_limit {ι:Type*}{l:Filter ι}(u h J:ι→ℝ)(α:ℝ)(ap:0<α)
    (U:Tendsto u l (𝓝 0))(H:Tendsto h l (𝓝 α))(C:Tendsto J l (𝓝 0)):
    Tendsto (fun n=>fourthMissNormalized (u n) (h n) (J n)) l (𝓝 (1/α)):=by
  have A:ContinuousAt (fun x:ℝ×ℝ×ℝ=>fourthMissNormalized x.1 x.2.1 x.2.2) (0,α,0):=by
    unfold fourthMissNormalized
    fun_prop (disch:=norm_num [ap.ne'])
  simpa [fourthMissNormalized] using A.tendsto.comp (U.prodMk_nhds (H.prodMk_nhds C))

theorem fourth_gap_rem_limit {ι:Type*}{l:Filter ι}(u v h L K:ι→ℝ)(b α:ℝ)(bp:0<b)(ap:0<α)
    (U:Tendsto u l (𝓝 0))(V:Tendsto v l (𝓝 b))(H:Tendsto h l (𝓝 α))
    (M:Tendsto L l (𝓝 (1/α)))(C:Tendsto K l (𝓝 (1/(2*b*α^2)))):
    Tendsto (fun n=>fourthGapRemainder (u n) (v n) (h n) (L n) (K n)) l (𝓝 (3/2+1/(2*b*α^2))) :=by
  have A:ContinuousAt (fun x:ℝ×ℝ×ℝ×ℝ×ℝ=>fourthGapRemainder x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (0,b,α,1/α,1/(2*b*α^2)):=by
    unfold fourthGapRemainder
    fun_prop (disch:=norm_num [bp.ne',ap.ne'])
  have Z:=A.tendsto.comp (U.prodMk_nhds (V.prodMk_nhds (H.prodMk_nhds (M.prodMk_nhds C))))
  convert Z using 1
  simp [fourthGapRemainder]
  field_simp [bp.ne',ap.ne'] <;> ring

theorem fourth_rev_rem_limit {ι:Type*}{l:Filter ι}(u v h L:ι→ℝ)(b α:ℝ)(bp:0<b)(ap:0<α)
    (U:Tendsto u l (𝓝 0))(V:Tendsto v l (𝓝 b))(H:Tendsto h l (𝓝 α))
    (M:Tendsto L l (𝓝 (1/α))):
    Tendsto (fun n=>fourthRevRemainder (u n) (v n) (h n) (L n)) l (𝓝 0):=by
  have A:ContinuousAt (fun x:ℝ×ℝ×ℝ×ℝ=>fourthRevRemainder x.1 x.2.1 x.2.2.1 x.2.2.2)
      (0,b,α,1/α):=by
    unfold fourthRevRemainder
    fun_prop (disch:=norm_num [bp.ne',ap.ne'])
  simpa [fourthRevRemainder] using A.tendsto.comp (U.prodMk_nhds (V.prodMk_nhds (H.prodMk_nhds M)))

#print axioms fourth_miss_normalized_identity
#print axioms fourth_gap_rem_identity
#print axioms fourth_rev_rem_identity
#print axioms fourth_miss_normalized_limit
#print axioms fourth_gap_rem_limit
#print axioms fourth_rev_rem_limit
end
end HeterogeneousSure
end OrderValue
