import MathProofs.OrderValueActiveSecondOrder.FourthOrderWindow
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- All-miss term expressed in normalized quantities; the apparent
singularity has a finite scaled limit. -/
theorem fourth_miss_scaled (u T Y M:ℝ)(up:0<u)(Mp:0<M)(Tp:0<T)(Yp:0<Y):
    1/(1+(T/u^2)*(Y*u^3/(M*u^2)))/u=M/(u*M+T*Y):=by
  field_simp [up.ne',Mp.ne',show u*M+T*Y≠0 by positivity] <;> ring

/-- Mesoscopic prefix error divided by the crossing slope.  All
exponents are nonnegative in c=u^(1/4), so there is no hidden
loss at the target order. -/
def fourthGlobalErrorScaled (c ν B J P p n:ℝ):ℝ:=
  ν*B*J*c^3/p + (P/p)*(ν^3*c/(2*n^2)+ν^3*c/(1-ν*c^11))

theorem fourth_global_error_identity (c ν B J P p n:ℝ)(cp:0<c)(pp:0<p)(np:0<n)(den:0<1-ν*c^11):
    let k:=ν/c^5
    let m:=1/c^16
    let t2:=n/c^8
    let p0:=p*c^8
    let P0:=P*c^8
    let B0:=B*c^12
    let J0:=J*c^4
    k*(B0*J0+P0*(k^2/(2*t2^2)+k^2/(m-k)))/p0=fourthGlobalErrorScaled c ν B J P p n:=by
  dsimp only [fourthGlobalErrorScaled]
  have E:1/c^16-ν/c^5=(1-ν*c^11)/c^16:=by field_simp [cp.ne'] <;> ring
  rw [E]
  field_simp [cp.ne',pp.ne',np.ne',den.ne'] <;> ring

theorem fourth_global_error_limit (c ν B J P p n:ℕ→ℝ)(b J0:ℝ)(bp:0<b)
    (C:Tendsto c atTop (𝓝 0))(N:Tendsto ν atTop (𝓝 1))(L:Tendsto B atTop (𝓝 0))
    (JL:Tendsto J atTop (𝓝 J0))(PL:Tendsto P atTop (𝓝 (1/b)))(pL:Tendsto p atTop (𝓝 (1/b)))
    (nL:Tendsto n atTop (𝓝 (b/2))):
    Tendsto (fun i=>fourthGlobalErrorScaled (c i) (ν i) (B i) (J i) (P i) (p i) (n i)) atTop (𝓝 0):=by
  have H:ContinuousAt (fun x:ℝ×ℝ×ℝ×ℝ×ℝ×ℝ×ℝ=>fourthGlobalErrorScaled
    x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
      (0,1,0,J0,1/b,1/b,b/2):=by
    unfold fourthGlobalErrorScaled
    fun_prop (disch:=norm_num [bp.ne'])
  simpa [fourthGlobalErrorScaled] using H.tendsto.comp
    (C.prodMk_nhds (N.prodMk_nhds (L.prodMk_nhds (JL.prodMk_nhds (PL.prodMk_nhds (pL.prodMk_nhds nL))))))

/-- The normalized error in the effective crossing displacement.
Here Δ=(P-p)/u³, e=E/p and a=tail/u are all vanishing. -/
def fourthGlobalSScaled (u v h Pbar Δ e a:ℝ):ℝ:=
  Δ*(Pbar+1/v)*v^2/h-Δ*u*v -(Pbar*v)*(Pbar*v/h-u)*a-e

theorem fourth_global_s_identity (u v h Pbar Δ e a:ℝ)
    (up:0<u)(vp:0<v)(hp:0<h)(Pp:0<Pbar)
    (diff:Pbar-1/v=Δ*u):
    let p:=u^2/v
    let Y:=h*u^3/v
    let P:=Pbar*u^2
    let ρ:=Y/P
    let E:=e*p
    let L:=P*(1-ρ)*(1-a*u)/ρ
    (L-E-(p^2/Y-p))/p=fourthGlobalSScaled u v h Pbar Δ e a:=by
  dsimp only [fourthGlobalSScaled]
  have F:Pbar=1/v+Δ*u:=by linarith only [diff]
  have E1:(Pbar^2-(1/v)^2)/u=Δ*(Pbar+1/v):=by
    rw [sq_sub_sq,diff]
    rw [←mul_assoc,mul_div_cancel_right₀ _ up.ne']
    ring
  have K:(Pbar-1/v)=Δ*u:=diff
  calc
    _=(Pbar^2-(1/v)^2)/u*v^2/h-(Pbar-1/v)*v-(Pbar*v)*(Pbar*v/h-u)*a-e:=by
      field_simp [up.ne',vp.ne',hp.ne',Pp.ne'] <;> ring
    _=_:=by rw [E1,K] <;> ring

theorem fourthGlobalSScaled_limit (u v h Pbar Δ e a:ℕ→ℝ)(b α:ℝ)(bp:0<b)(ap:0<α)
    (U:Tendsto u atTop (𝓝 0))(V:Tendsto v atTop (𝓝 b))(H:Tendsto h atTop (𝓝 α))
    (P:Tendsto Pbar atTop (𝓝 (1/b)))(D:Tendsto Δ atTop (𝓝 0))
    (E:Tendsto e atTop (𝓝 0))(A:Tendsto a atTop (𝓝 0)):
    Tendsto (fun i=>fourthGlobalSScaled (u i) (v i) (h i) (Pbar i) (Δ i) (e i) (a i)) atTop (𝓝 0):=by
  have C:ContinuousAt (fun x:ℝ×ℝ×ℝ×ℝ×ℝ×ℝ×ℝ=>fourthGlobalSScaled
    x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
      (0,b,α,1/b,0,0,0):=by
    unfold fourthGlobalSScaled
    fun_prop (disch:=norm_num [bp.ne',ap.ne'])
  simpa [fourthGlobalSScaled] using C.tendsto.comp
    (U.prodMk_nhds (V.prodMk_nhds (H.prodMk_nhds (P.prodMk_nhds (D.prodMk_nhds (E.prodMk_nhds A))))))

#print axioms fourth_miss_scaled
#print axioms fourth_global_error_identity
#print axioms fourth_global_error_limit
#print axioms fourth_global_s_identity
#print axioms fourthGlobalSScaled_limit
end
end HeterogeneousSure
end OrderValue
