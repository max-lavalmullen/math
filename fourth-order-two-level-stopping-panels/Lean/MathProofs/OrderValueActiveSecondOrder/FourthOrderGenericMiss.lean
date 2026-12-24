import MathProofs.OrderValueActiveSecondOrder.FourthOrderGenericLimits
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000
theorem fourthGeneric_noHit_limit (t a:ℕ→ℕ)(b α:ℝ)(bp:0<b)(ap:0<α)
    (V:Tendsto (fourthGenericV t) atTop (𝓝 b))(H:Tendsto (fourthGenericH a) atTop (𝓝 α)):
    Tendsto (fun m:ℕ=>noHitLow (m-a m) (m+2) (t m+2)) atTop (𝓝 0):=by
  let v:=fourthGenericV t
  let h:=fourthGenericH a
  let u:=fourthU
  have U:=fourthU_limit
  have F:Tendsto (fun m=>u m*(1+2*u m^4)/((v m+2*u m^2)*(h m+2*u m^3))) atTop (𝓝 0):=by
    have A:ContinuousAt (fun x:ℝ×ℝ×ℝ=>x.1*(1+2*x.1^4)/((x.2.1+2*x.1^2)*(x.2.2+2*x.1^3))) (0,b,α):=by
      fun_prop (disch:=norm_num [bp.ne',ap.ne'])
    simpa [Function.comp_def] using A.tendsto.comp (U.prodMk_nhds (V.prodMk_nhds H))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds F
  · exact Eventually.of_forall (fun m=>by unfold noHitLow;positivity)
  · filter_upwards [fourth_generic_parameters t a b α bp ap V H,V.eventually_const_lt bp,H.eventually_const_lt ap] with m hm vp hp
    let a0:=a m
    let t0:=t m
    have am:a0≤m:=hm.2.2.2.1.le
    have tm:t0≤m:=by have J:=hm.2.2.2.2.1;change t0+fourthN m≤m at J;omega
    have B:=noHitLow_inverse_linear (m-a0) (m+2) (t0+2) (by omega) (by omega) (by omega)
    rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub am,Nat.cast_add,Nat.cast_ofNat,show (m:ℝ)+2-((m:ℝ)-(a0:ℝ))=(a0:ℝ)+2 by ring] at B
    change noHitLow (m-a0) (m+2) (t0+2)≤_
    apply B.trans
    have Z:0<((t0:ℝ)+2)*(((a0:ℝ)+2)/((m:ℝ)+2)):=by positivity
    apply (show 1/(1+((t0:ℝ)+2)*(((a0:ℝ)+2)/((m:ℝ)+2)))≤1/(((t0:ℝ)+2)*(((a0:ℝ)+2)/((m:ℝ)+2))) from
      one_div_le_one_div_of_le Z (by linarith)).trans_eq
    obtain ⟨M,T,A,_,_,_⟩:=fourthGeneric_normalized m hm.1 t a
    change (m:ℝ)=1/(u m)^4 at M
    change (t0:ℝ)=v m/(u m)^2 at T
    change (a0:ℝ)=h m/(u m)^3 at A
    rw [M,T,A]
    have up:0<u m:=by dsimp [u,fourthU];have:=fourthW_pos m hm.1;positivity
    field_simp [up.ne',show v m+2*u m^2≠0 by positivity,show h m+2*u m^3≠0 by positivity,show 1+2*u m^4≠0 by positivity] <;> ring

theorem fourthGeneric_noHit_full_limit (a:ℕ→ℕ):
    Tendsto (fun m:ℕ=>noHitLow (m-a m) (m+2) (m+2)) atTop (𝓝 0):=by
  apply (tendsto_const_nhds (x:=(0:ℝ))).congr
  intro m
  unfold noHitLow
  have H: m-a m<m+2:=by omega
  rw [Nat.choose_eq_zero_of_lt H,Nat.cast_zero,zero_div]

theorem fourthGeneric_miss_norm (a:ℕ→ℕ)(m k:ℕ)(mp:0<m)(km:k≤m)(am:a m≤m):
    fourthU m*fourthPanelMiss m k (a m)=fourthMissNormalized (fourthU m) (fourthGenericH a m) (noHitLow (m-a m) (m+2) (k+2)):=by
  have up:0<fourthU m:=by unfold fourthU;have:=fourthW_pos m mp;positivity
  obtain ⟨M,_,A,_,_,_⟩:=fourthGeneric_normalized m mp a a
  rw [fourthPanel_miss_exact m k (a m) km am,M,A]
  unfold fourthMissNormalized
  have H0:0≤fourthGenericH a m:=by unfold fourthGenericH;have:=fourthW_pos m mp;positivity
  field_simp [up.ne',show fourthGenericH a m+2*(fourthU m)^3≠0 by positivity,show 1+fourthU m^4≠0 by positivity] <;> ring

theorem fourthGeneric_miss_limits (t a:ℕ→ℕ)(b α:ℝ)(bp:0<b)(ap:0<α)
    (V:Tendsto (fourthGenericV t) atTop (𝓝 b))(H:Tendsto (fourthGenericH a) atTop (𝓝 α)):
    Tendsto (fun m:ℕ=>fourthU m*fourthPanelMiss m (t m) (a m)) atTop (𝓝 (1/α)) ∧
    Tendsto (fun m:ℕ=>fourthU m*fourthPanelMiss m m (a m)) atTop (𝓝 (1/α)):=by
  constructor
  · apply (fourth_miss_normalized_limit fourthU (fourthGenericH a) _ α ap fourthU_limit H (fourthGeneric_noHit_limit t a b α bp ap V H)).congr'
    filter_upwards [fourth_generic_parameters t a b α bp ap V H] with m hm
    symm
    exact fourthGeneric_miss_norm a m _ hm.1 (by have J:=hm.2.2.2.2.1;change t m+fourthN m≤m at J;omega) hm.2.2.2.1.le 
  · apply (fourth_miss_normalized_limit fourthU (fourthGenericH a) _ α ap fourthU_limit H (fourthGeneric_noHit_full_limit a)).congr'
    filter_upwards [fourth_generic_parameters t a b α bp ap V H] with m hm
    symm
    exact fourthGeneric_miss_norm a m _ hm.1 le_rfl hm.2.2.2.1.le 

#print axioms fourthGeneric_miss_limits
end
end HeterogeneousSure
end OrderValue
