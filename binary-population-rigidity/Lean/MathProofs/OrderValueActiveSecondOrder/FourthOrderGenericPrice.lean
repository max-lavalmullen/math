import MathProofs.OrderValueActiveSecondOrder.FourthOrderGenericMiss
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000
def fourthGenericG4 (tfun afun:ℕ→ℕ)(m:ℕ):ℝ:=
  fourthGapRemainder (fourthU m) (fourthGenericV tfun m) (fourthGenericH afun m)
    (fourthU m*fourthPanelMiss m (tfun m) (afun m))
    (fourthPanelClip m (tfun m) (afun m) (fourthPanelQ m))
def fourthGenericR4 (tfun afun:ℕ→ℕ)(m:ℕ):ℝ:=
  fourthRevRemainder (fourthU m) (fourthGenericV tfun m) (fourthGenericH afun m)
    (fourthU m*fourthPanelMiss m m (afun m))
def fourthGenericR (tfun afun:ℕ→ℕ)(m:ℕ):ℝ:=fourthPanelRev m (tfun m) (afun m) (fourthPanelQ m)
def fourthGenericD4 (tfun afun:ℕ→ℕ)(m:ℕ):ℝ:=fourthGenericR4 tfun afun m+3*fourthGenericR tfun afun m+2*fourthU m^4*fourthGenericR tfun afun m
def fourthGenericPrice (tfun afun:ℕ→ℕ)(m:ℕ):ℝ:=
  (m:ℝ)*fourthPanelGap m (tfun m) (afun m) (fourthPanelQ m)/(((m:ℝ)+1)*((m:ℝ)+2)*fourthGenericR tfun afun m)
def fourthGenericCost (tfun afun:ℕ→ℕ)(b α:ℝ)(m:ℕ):ℝ:=
  (2/5-fourthGenericPrice tfun afun m-2*b/5*fourthU m^2-4/(5*α)*fourthU m^3)/fourthU m^4

/-- Exact expansions for the concrete finite-panel sums, including all
rounding, finite-population and clipping corrections. -/
theorem fourthGeneric_rem_exact (tfun afun:ℕ→ℕ)(m:ℕ)(mp:0<m)(tp:0<tfun m)
    (tm:tfun m≤m)(ap:0<afun m)(am:afun m<m):
    let u:=fourthU m
    let v:=fourthGenericV tfun m
    let h:=fourthGenericH afun m
    u^4*fourthPanelGap m (tfun m) (afun m) (fourthPanelQ m)=
      1-v*u^2/2-(1/h+h/v)*u^3+fourthGenericG4 tfun afun m*u^4 ∧
    fourthGenericR tfun afun m=5/2+u^2/(2*v)+fourthGenericR4 tfun afun m*u^4:=by
  dsimp only
  let u:=fourthU m
  let v:=fourthGenericV tfun m
  let h:=fourthGenericH afun m
  let t:=tfun m
  let a:=afun m
  let q:=fourthPanelQ m
  let L:=u*fourthPanelMiss m t a
  let Mfull:=u*fourthPanelMiss m m a
  let K:=fourthPanelClip m t a q
  have up:0<u:=by dsimp [u,fourthU];have:=fourthW_pos m mp;positivity
  have vp:0<v:=by dsimp [v,fourthGenericV];change 0<(t:ℝ)/_;exact div_pos (by exact_mod_cast tp) (pow_pos (fourthW_pos m mp) 2)
  have hp:0<h:=by dsimp [h,fourthGenericH];change 0<(a:ℝ)/_;exact div_pos (by exact_mod_cast ap) (pow_pos (fourthW_pos m mp) 3)
  obtain ⟨Mm,T,A,_,_,_⟩:=fourthGeneric_normalized m mp tfun afun
  change (m:ℝ)=1/u^4 at Mm
  change (t:ℝ)=v/u^2 at T
  change (a:ℝ)=h/u^3 at A
  have EL:fourthPanelMiss m t a=L/u:=by dsimp [L];field_simp [up.ne']
  have EM:fourthPanelMiss m m a=Mfull/u:=by dsimp [Mfull];field_simp [up.ne']
  constructor
  · have E:=fourthPanel_gap_exact m t a tp tm am q
    change fourthPanelGap m t a q=q*((t:ℝ)+3)/2-q*((m:ℝ)+1)/((a:ℝ)+1)+
      q*((m:ℝ)+1)/((t:ℝ)*((a:ℝ)+1))*fourthPanelMiss m t a+((m:ℝ)-t)*(q-(a:ℝ)/((t:ℝ)*(m:ℝ)))-K at E
    rw [EL] at E
    change u^4*fourthPanelGap m t a q=_
    rw [E,Mm,T,A]
    exact fourth_gap_rem_identity u v h L K up vp hp
  · have E:=fourthPanel_rev_exact m t a tp tm am q
    change fourthPanelRev m t a q=(1+q+1+q*(1+q))/2+
      (q*(m:ℝ)*((m:ℝ)+3)/(2*(t:ℝ))-q*(m:ℝ)*((m:ℝ)+1)/((t:ℝ)*((a:ℝ)+1))+
      q*((m:ℝ)+1)/((t:ℝ)*((a:ℝ)+1))*fourthPanelMiss m m a)/(((m:ℝ)+1)*((m:ℝ)+2)) at E
    rw [EM] at E
    change fourthPanelRev m t a q=_
    rw [E,Mm,T,A]
    exact fourth_rev_rem_identity u v h Mfull up vp hp

theorem fourthGeneric_cost_exact (tfun afun:ℕ→ℕ)(m:ℕ)(mp:0<m)(tp:0<tfun m)
    (tm:tfun m≤m)(ap:0<afun m)(am:afun m<m):
    let u:=fourthU m
    let v:=fourthGenericV tfun m
    let h:=fourthGenericH afun m
    fourthGenericPrice tfun afun m=(1-v*u^2/2-(1/h+h/v)*u^3+fourthGenericG4 tfun afun m*u^4)/
      (5/2+u^2/(2*v)+fourthGenericD4 tfun afun m*u^4):=by
  dsimp only
  let u:=fourthU m
  let v:=fourthGenericV tfun m
  let h:=fourthGenericH afun m
  let g:=fourthPanelGap m (tfun m) (afun m) (fourthPanelQ m)
  let R:=fourthGenericR tfun afun m
  have up:0<u:=by dsimp [u,fourthU];have:=fourthW_pos m mp;positivity
  have ⟨G,Re⟩:=fourthGeneric_rem_exact tfun afun m mp tp tm ap am
  have E:(m:ℝ)=1/u^4:=(fourthGeneric_normalized m mp tfun afun).1
  have D:(1+u^4)*(1+2*u^4)*R=5/2+u^2/(2*v)+fourthGenericD4 tfun afun m*u^4:=by
    unfold fourthGenericD4
    change (1+u^4)*(1+2*u^4)*R=5/2+u^2/(2*v)+(fourthGenericR4 tfun afun m+3*R+2*u^4*R)*u^4
    change R=5/2+u^2/(2*v)+fourthGenericR4 tfun afun m*u^4 at Re
    linear_combination Re
  change (m:ℝ)*g/(((m:ℝ)+1)*((m:ℝ)+2)*R)=_
  rw [←D,←G,E]
  -- cancellation without assuming a nonzero revealed value (division by zero is total).
  have F:(1/u^4+1)*(1/u^4+2)*R=((1+u^4)*(1+2*u^4)*R)/u^8:=by field_simp [up.ne'] <;> ring <;> simp
  rw [F,div_div_eq_mul_div]
  congr 1
  field_simp [up.ne'] <;> ring

theorem fourthGeneric_remainders_limit (t a:ℕ→ℕ)(b α:ℝ)(bp:0<b)(ap:0<α)
    (V:Tendsto (fourthGenericV t) atTop (𝓝 b))(H:Tendsto (fourthGenericH a) atTop (𝓝 α)):
    Tendsto (fourthGenericG4 t a) atTop (𝓝 (3/2+1/(2*b*α^2))) ∧
    Tendsto (fourthGenericD4 t a) atTop (𝓝 (15/2)):=by
  let u:=fourthU
  let v:=fourthGenericV t
  let h:=fourthGenericH a
  have U:=fourthU_limit
  have ⟨L,M⟩:=fourthGeneric_miss_limits t a b α bp ap V H
  have C:=fourthGeneric_clip_limit t a b α bp ap V H
  have G:Tendsto (fourthGenericG4 t a) atTop (𝓝 (3/2+1/(2*b*α^2))):=fourth_gap_rem_limit u v h _ _ b α bp ap U V H L C
  have R4:Tendsto (fourthGenericR4 t a) atTop (𝓝 0):=fourth_rev_rem_limit u v h _ b α bp ap U V H M
  have valid:=fourth_generic_parameters t a b α bp ap V H
  have R:Tendsto (fourthGenericR t a) atTop (𝓝 (5/2)):=by
    have Q:Tendsto (fun m=>5/2+u m^2/(2*v m)+fourthGenericR4 t a m*u m^4) atTop (𝓝 (5/2:ℝ)):=by
      simpa using (((tendsto_const_nhds (x:=(5/2:ℝ))).add ((U.pow 2).div ((tendsto_const_nhds (x:=(2:ℝ))).mul V) (by positivity))).add (R4.mul (U.pow 4)))
    apply Q.congr'
    filter_upwards [valid] with m hm
    exact (fourthGeneric_rem_exact t a m hm.1 (by omega) (by omega) hm.2.2.1 hm.2.2.2.1).2.symm
  have D:Tendsto (fourthGenericD4 t a) atTop (𝓝 (15/2)):=by
    convert (R4.add ((tendsto_const_nhds (x:=(3:ℝ))).mul R)).add (((tendsto_const_nhds (x:=(2:ℝ))).mul (U.pow 4)).mul R) using 1 <;> norm_num [fourthGenericD4]
  exact ⟨G,D⟩

#print axioms fourthGeneric_rem_exact
#print axioms fourthGeneric_cost_exact
#print axioms fourthGeneric_remainders_limit
end
end HeterogeneousSure
end OrderValue
