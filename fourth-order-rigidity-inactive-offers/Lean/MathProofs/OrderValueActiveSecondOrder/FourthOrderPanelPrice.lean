import MathProofs.OrderValueActiveSecondOrder.FourthOrderPanelMiss
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

def fourthPanelG4 (b α s:ℝ)(m:ℕ):ℝ:=
  fourthGapRemainder (fourthU m) (fourthPanelV b s m) (fourthPanelH α m)
    (fourthU m*fourthPanelMiss m (fourthPanelT b s m) (fourthPanelA α m))
    (fourthPanelClip m (fourthPanelT b s m) (fourthPanelA α m) (fourthPanelQ m))
def fourthPanelR4 (b α s:ℝ)(m:ℕ):ℝ:=
  fourthRevRemainder (fourthU m) (fourthPanelV b s m) (fourthPanelH α m)
    (fourthU m*fourthPanelMiss m m (fourthPanelA α m))
def fourthPanelR (b α s:ℝ)(m:ℕ):ℝ:=fourthPanelRev m (fourthPanelT b s m) (fourthPanelA α m) (fourthPanelQ m)
def fourthPanelD4 (b α s:ℝ)(m:ℕ):ℝ:=fourthPanelR4 b α s m+3*fourthPanelR b α s m+2*fourthU m^4*fourthPanelR b α s m
def fourthPanelPrice (b α s:ℝ)(m:ℕ):ℝ:=
  (m:ℝ)*fourthPanelGap m (fourthPanelT b s m) (fourthPanelA α m) (fourthPanelQ m)/(((m:ℝ)+1)*((m:ℝ)+2)*fourthPanelR b α s m)
def fourthPanelCost (b α s:ℝ)(m:ℕ):ℝ:=
  (2/5-fourthPanelPrice b α s m-2*b/5*fourthU m^2-4/(5*α)*fourthU m^3)/fourthU m^4

/-- Exact expansions for the concrete finite-panel sums, including all
rounding, finite-population and clipping corrections. -/
theorem fourthPanel_rem_exact (b α s:ℝ)(m:ℕ)(mp:0<m)(tp:0<fourthPanelT b s m)
    (tm:fourthPanelT b s m≤m)(ap:0<fourthPanelA α m)(am:fourthPanelA α m<m):
    let u:=fourthU m
    let v:=fourthPanelV b s m
    let h:=fourthPanelH α m
    u^4*fourthPanelGap m (fourthPanelT b s m) (fourthPanelA α m) (fourthPanelQ m)=
      1-v*u^2/2-(1/h+h/v)*u^3+fourthPanelG4 b α s m*u^4 ∧
    fourthPanelR b α s m=5/2+u^2/(2*v)+fourthPanelR4 b α s m*u^4:=by
  dsimp only
  let u:=fourthU m
  let v:=fourthPanelV b s m
  let h:=fourthPanelH α m
  let t:=fourthPanelT b s m
  let a:=fourthPanelA α m
  let q:=fourthPanelQ m
  let L:=u*fourthPanelMiss m t a
  let Mfull:=u*fourthPanelMiss m m a
  let K:=fourthPanelClip m t a q
  have up:0<u:=by dsimp [u,fourthU];have:=fourthW_pos m mp;positivity
  have vp:0<v:=by dsimp [v,fourthPanelV,fourthV];change 0<(t:ℝ)/_;exact div_pos (by exact_mod_cast tp) (pow_pos (fourthW_pos m mp) 2)
  have hp:0<h:=by dsimp [h,fourthPanelH,refinedQ];change 0<(a:ℝ)/_;exact div_pos (by exact_mod_cast ap) (pow_pos (fourthW_pos m mp) 3)
  obtain ⟨Mm,T,A,_,_,_⟩:=fourthPanel_normalized m mp b s α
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

theorem fourthPanel_cost_exact (b α s:ℝ)(m:ℕ)(mp:0<m)(tp:0<fourthPanelT b s m)
    (tm:fourthPanelT b s m≤m)(ap:0<fourthPanelA α m)(am:fourthPanelA α m<m):
    let u:=fourthU m
    let v:=fourthPanelV b s m
    let h:=fourthPanelH α m
    fourthPanelPrice b α s m=(1-v*u^2/2-(1/h+h/v)*u^3+fourthPanelG4 b α s m*u^4)/
      (5/2+u^2/(2*v)+fourthPanelD4 b α s m*u^4):=by
  dsimp only
  let u:=fourthU m
  let v:=fourthPanelV b s m
  let h:=fourthPanelH α m
  let g:=fourthPanelGap m (fourthPanelT b s m) (fourthPanelA α m) (fourthPanelQ m)
  let R:=fourthPanelR b α s m
  have up:0<u:=by dsimp [u,fourthU];have:=fourthW_pos m mp;positivity
  have ⟨G,Re⟩:=fourthPanel_rem_exact b α s m mp tp tm ap am
  have E:(m:ℝ)=1/u^4:=(fourthPanel_normalized m mp b s α).1
  have D:(1+u^4)*(1+2*u^4)*R=5/2+u^2/(2*v)+fourthPanelD4 b α s m*u^4:=by
    unfold fourthPanelD4
    change (1+u^4)*(1+2*u^4)*R=5/2+u^2/(2*v)+(fourthPanelR4 b α s m+3*R+2*u^4*R)*u^4
    change R=5/2+u^2/(2*v)+fourthPanelR4 b α s m*u^4 at Re
    linear_combination Re
  change (m:ℝ)*g/(((m:ℝ)+1)*((m:ℝ)+2)*R)=_
  rw [←D,←G,E]
  -- cancellation without assuming a nonzero revealed value (division by zero is total).
  have F:(1/u^4+1)*(1/u^4+2)*R=((1+u^4)*(1+2*u^4)*R)/u^8:=by field_simp [up.ne'] <;> ring <;> simp
  rw [F,div_div_eq_mul_div]
  congr 1
  field_simp [up.ne'] <;> ring

/-- Exact fourth-order coefficient for the rounded two-level family at
every sufficiently large integer active horizon. -/
theorem fourthPanel_cost_limit (b α s:ℝ)(bp:0<b)(ap:0<α)(s0:0≤s)(b2:b^2=2/5)(a2:α^2=b):
    Tendsto (fourthPanelCost b α s) atTop (𝓝 (fourthShiftCorrectedCost b α s)):=by
  let u:=fourthU
  let v:=fourthPanelV b s
  let h:=fourthPanelH α
  have U:=fourthU_limit
  have V:Tendsto v atTop (𝓝 b):=(fourth_V_limit b s bp s0).comp fourthW_grows
  have H:Tendsto h atTop (𝓝 α):=(refined_parameter_limits b α bp ap).2.2.2.comp fourthW_grows
  have S:Tendsto (fun m=>(v m-b)/u m) atTop (𝓝 s):=(fourth_shift_limit b s bp s0).comp fourthW_grows
  have W:Tendsto (fun m=>(h m-α)^2/u m) atTop (𝓝 0):=(fourth_high_count_quadratic_limit α ap).comp fourthW_grows
  have ⟨L,M⟩:=fourthPanel_miss_limits b α s bp ap s0
  have C:=fourthPanel_clip_limit b α s bp ap s0
  have G:Tendsto (fourthPanelG4 b α s) atTop (𝓝 (3/2+1/(2*b*α^2))):=fourth_gap_rem_limit u v h _ _ b α bp ap U V H L C
  have R4:Tendsto (fourthPanelR4 b α s) atTop (𝓝 0):=fourth_rev_rem_limit u v h _ b α bp ap U V H M
  have valid:=fourth_parameters_eventually b α s bp ap s0
  have R:Tendsto (fourthPanelR b α s) atTop (𝓝 (5/2)):=by
    have Q: Tendsto (fun m=>5/2+u m^2/(2*v m)+fourthPanelR4 b α s m*u m^4) atTop (𝓝 (5/2:ℝ)):=by
      simpa using (((tendsto_const_nhds (x:=(5/2:ℝ))).add ((U.pow 2).div ((tendsto_const_nhds (x:=(2:ℝ))).mul V) (by positivity))).add (R4.mul (U.pow 4)))
    apply Q.congr'
    filter_upwards [valid] with m hm
    dsimp only at hm
    exact (fourthPanel_rem_exact b α s m hm.1 (by unfold fourthPanelT;omega)
      (by have J:=hm.2.2.2.2.1;change fourthPanelT b s m+fourthN m≤m at J;omega)
      hm.2.2.1 hm.2.2.2.1).2.symm
  have D:Tendsto (fourthPanelD4 b α s) atTop (𝓝 (15/2)):=by
    convert (R4.add ((tendsto_const_nhds (x:=(3:ℝ))).mul R)).add (((tendsto_const_nhds (x:=(2:ℝ))).mul (U.pow 4)).mul R) using 1 <;> norm_num [fourthPanelD4]
  have P:∀ᶠ m:ℕ in atTop,0<u m ∧ 0<v m ∧ 0<h m:=by
    filter_upwards [eventually_gt_atTop (0:ℕ),V.eventually_const_lt bp,H.eventually_const_lt ap] with m mp hv hh
    exact ⟨by dsimp [u,fourthU];have:=fourthW_pos m mp;positivity,hv,hh⟩
  apply (fourth_normalized_limit b α s bp ap b2 a2 u v h (fourthPanelG4 b α s) (fourthPanelD4 b α s) U V H S W G D P).congr'
  filter_upwards [valid] with m hm
  dsimp only at hm
  have E:=fourthPanel_cost_exact b α s m hm.1 (by unfold fourthPanelT;omega)
    (by have J:=hm.2.2.2.2.1;change fourthPanelT b s m+fourthN m≤m at J;omega) hm.2.2.1 hm.2.2.2.1
  unfold fourthPanelCost
  rw [E]

#print axioms fourthPanel_rem_exact
#print axioms fourthPanel_cost_exact
#print axioms fourthPanel_cost_limit
end
end HeterogeneousSure
end OrderValue
