import MathProofs.OrderValueActiveSecondOrder.FourthOrderPanelLimits
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

def fourthPanelMiss (m t a:ℕ):ℝ:=∑ j∈range t,noHitLow (m-a) (m+1) (j+2)

theorem fourthPanel_miss_exact (m t a:ℕ)(tm:t≤m)(am:a≤m):
    fourthPanelMiss m t a=((m:ℝ)+2)/((a:ℝ)+2)*(1-noHitLow (m-a) (m+2) (t+2))-1-((m:ℝ)-(a:ℝ))/((m:ℝ)+1):=by
  unfold fourthPanelMiss
  rw [noHitLow_shifted_sum (m-a) m t (by omega) tm,Nat.cast_sub am,show (m:ℝ)+2-((m:ℝ)-(a:ℝ))=(a:ℝ)+2 by ring]

theorem fourthPanel_noHit_limit (b α s:ℝ)(bp:0<b)(ap:0<α)(s0:0≤s):
    Tendsto (fun m:ℕ=>noHitLow (m-fourthPanelA α m) (m+2) (fourthPanelT b s m+2)) atTop (𝓝 0):=by
  let v:=fourthPanelV b s
  let h:=fourthPanelH α
  let u:=fourthU
  have V:Tendsto v atTop (𝓝 b):=(fourth_V_limit b s bp s0).comp fourthW_grows
  have H:Tendsto h atTop (𝓝 α):=(refined_parameter_limits b α bp ap).2.2.2.comp fourthW_grows
  have U:=fourthU_limit
  have F:Tendsto (fun m=>u m*(1+2*u m^4)/((v m+2*u m^2)*(h m+2*u m^3))) atTop (𝓝 0):=by
    have A:ContinuousAt (fun x:ℝ×ℝ×ℝ=>x.1*(1+2*x.1^4)/((x.2.1+2*x.1^2)*(x.2.2+2*x.1^3))) (0,b,α):=by
      fun_prop (disch:=norm_num [bp.ne',ap.ne'])
    simpa [Function.comp_def] using A.tendsto.comp (U.prodMk_nhds (V.prodMk_nhds H))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds F
  · exact Eventually.of_forall (fun m=>by unfold noHitLow;positivity)
  · filter_upwards [fourth_parameters_eventually b α s bp ap s0,V.eventually_const_lt bp,H.eventually_const_lt ap] with m hm vp hp
    dsimp only at hm
    let a:=fourthPanelA α m
    let t:=fourthPanelT b s m
    have am:a≤m:=hm.2.2.2.1.le
    have tm:t≤m:=by have J:=hm.2.2.2.2.1;change t+fourthN m≤m at J;omega
    have B:=noHitLow_inverse_linear (m-a) (m+2) (t+2) (by omega) (by omega) (by omega)
    rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub am,Nat.cast_add,Nat.cast_ofNat,show (m:ℝ)+2-((m:ℝ)-(a:ℝ))=(a:ℝ)+2 by ring] at B
    change noHitLow (m-a) (m+2) (t+2)≤_
    apply B.trans
    have Z:0<((t:ℝ)+2)*(((a:ℝ)+2)/((m:ℝ)+2)):=by positivity
    apply (show 1/(1+((t:ℝ)+2)*(((a:ℝ)+2)/((m:ℝ)+2)))≤1/(((t:ℝ)+2)*(((a:ℝ)+2)/((m:ℝ)+2))) from
      one_div_le_one_div_of_le Z (by linarith)).trans_eq
    obtain ⟨M,T,A,_,_,_⟩:=fourthPanel_normalized m hm.1 b s α
    change (m:ℝ)=1/(u m)^4 at M
    change (t:ℝ)=v m/(u m)^2 at T
    change (a:ℝ)=h m/(u m)^3 at A
    rw [M,T,A]
    have up:0<u m:=by dsimp [u,fourthU];have:=fourthW_pos m hm.1;positivity
    field_simp [up.ne',show v m+2*u m^2≠0 by positivity,show h m+2*u m^3≠0 by positivity,show 1+2*u m^4≠0 by positivity] <;> ring

theorem fourthPanel_noHit_full_limit (α:ℝ):
    Tendsto (fun m:ℕ=>noHitLow (m-fourthPanelA α m) (m+2) (m+2)) atTop (𝓝 0):=by
  apply (tendsto_const_nhds (x:=(0:ℝ))).congr
  intro m
  unfold noHitLow
  have H: m-fourthPanelA α m<m+2:=by omega
  rw [Nat.choose_eq_zero_of_lt H,Nat.cast_zero,zero_div]

theorem fourthPanel_miss_norm (m t a:ℕ)(mp:0<m)(tm:t≤m)(am:a≤m)(α:ℝ)(ha:a=fourthPanelA α m):
    fourthU m*fourthPanelMiss m t a=fourthMissNormalized (fourthU m) (fourthPanelH α m) (noHitLow (m-a) (m+2) (t+2)):=by
  have up:0<fourthU m:=by unfold fourthU;have:=fourthW_pos m mp;positivity
  obtain ⟨M,_,A,_,_,_⟩:=fourthPanel_normalized m mp 1 1 α
  have E:(a:ℝ)=fourthPanelH α m/fourthU m^3:=by rw [ha];exact A
  rw [fourthPanel_miss_exact m t a tm am,M,E]
  -- The identity also holds for zero high count, but only positive counts
  -- are needed subsequently. Its proof has no division by h.
  unfold fourthMissNormalized
  have H0:0≤fourthPanelH α m:=by unfold fourthPanelH refinedQ;have:=fourthW_pos m mp;positivity
  field_simp [up.ne',show fourthPanelH α m+2*(fourthU m)^3≠0 by positivity,show 1+fourthU m^4≠0 by positivity] <;> ring

theorem fourthPanel_miss_limits (b α s:ℝ)(bp:0<b)(ap:0<α)(s0:0≤s):
    Tendsto (fun m:ℕ=>fourthU m*fourthPanelMiss m (fourthPanelT b s m) (fourthPanelA α m)) atTop (𝓝 (1/α)) ∧
    Tendsto (fun m:ℕ=>fourthU m*fourthPanelMiss m m (fourthPanelA α m)) atTop (𝓝 (1/α)):=by
  have H:Tendsto (fourthPanelH α) atTop (𝓝 α):=(refined_parameter_limits b α bp ap).2.2.2.comp fourthW_grows
  constructor
  · apply (fourth_miss_normalized_limit fourthU (fourthPanelH α) _ α ap fourthU_limit H (fourthPanel_noHit_limit b α s bp ap s0)).congr'
    filter_upwards [fourth_parameters_eventually b α s bp ap s0] with m hm
    dsimp only at hm
    symm
    exact fourthPanel_miss_norm m _ _ hm.1 (by have J:=hm.2.2.2.2.1;change fourthPanelT b s m+fourthN m≤m at J;omega) hm.2.2.2.1.le α rfl
  · apply (fourth_miss_normalized_limit fourthU (fourthPanelH α) _ α ap fourthU_limit H (fourthPanel_noHit_full_limit α)).congr'
    filter_upwards [fourth_parameters_eventually b α s bp ap s0] with m hm
    dsimp only at hm
    symm
    exact fourthPanel_miss_norm m _ _ hm.1 le_rfl hm.2.2.2.1.le α rfl

#print axioms fourthPanel_miss_exact
#print axioms fourthPanel_noHit_limit
#print axioms fourthPanel_noHit_full_limit
#print axioms fourthPanel_miss_norm
#print axioms fourthPanel_miss_limits
end
end HeterogeneousSure
end OrderValue
