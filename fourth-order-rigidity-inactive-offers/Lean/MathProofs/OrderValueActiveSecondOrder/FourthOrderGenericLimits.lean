import MathProofs.OrderValueActiveSecondOrder.FourthOrderGenericParameters
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000
theorem fourthGeneric_normalized (m:ℕ)(mp:0<m)(t a:ℕ→ℕ):
    let u:=fourthU m
    let c:=fourthC m
    let v:=fourthGenericV t m
    let h:=fourthGenericH a m
    (m:ℝ)=1/u^4 ∧ (t m:ℝ)=v/u^2 ∧ (a m:ℝ)=h/u^3 ∧
    (m:ℝ)=1/c^16 ∧ (t m:ℝ)=v/c^8 ∧ (a m:ℝ)=h/c^12:=by
  dsimp only
  have wp:=fourthW_pos m mp
  have cp:=fourthC_pos m mp
  have M:(m:ℝ)=1/fourthU m^4:=by unfold fourthU;rw [inv_pow,one_div,inv_inv,fourthW_pow]
  have T:(t m:ℝ)=fourthGenericV t m/fourthU m^2:=by
    unfold fourthGenericV fourthU;field_simp [wp.ne']
  have A:(a m:ℝ)=fourthGenericH a m/fourthU m^3:=by
    unfold fourthGenericH fourthU;field_simp [wp.ne']
  exact ⟨M,T,A,by rw [M,←fourthC_pow m];ring,by rw [T,←fourthC_pow m];ring,by rw [A,←fourthC_pow m];ring⟩

theorem fourthGeneric_low_limit (t a:ℕ→ℕ)(b α:ℝ)(bp:0<b)(ap:0<α)
    (V:Tendsto (fourthGenericV t) atTop (𝓝 b))(H:Tendsto (fourthGenericH a) atTop (𝓝 α)):
    Tendsto (fun m:ℕ=>fourthPanelLowClip m (t m) (a m) (fourthPanelQ m)) atTop (𝓝 0):=by
  have F:Tendsto (fun m=>fourthPanelQ m*fourthU m^2/fourthGenericV t m+fourthGenericH a m*fourthU m) atTop (𝓝 0):=by
    simpa using ((fourthPanelQ_limit.mul (fourthU_limit.pow 2)).div V bp.ne').add (H.mul fourthU_limit)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds F
  · filter_upwards [fourth_generic_parameters t a b α bp ap V H] with m hm
    have E:=fourthPanel_low_bound m (t m) (a m) (by omega)
      (by omega) (by exact hm.2.2.2.1) (fourthPanelQ m) (by unfold fourthPanelQ;linarith only [hm.2.2.2.2.2.2.2.1])
    exact E.1
  · filter_upwards [fourth_generic_parameters t a b α bp ap V H] with m hm
    have E:=fourthPanel_low_bound m (t m) (a m) (by omega)
      (by omega) hm.2.2.2.1 (fourthPanelQ m) (by unfold fourthPanelQ;linarith only [hm.2.2.2.2.2.2.2.1])
    obtain ⟨M,T,A,_,_,_⟩:=fourthGeneric_normalized m hm.1 t a
    apply E.2.trans_eq
    rw [T,A,M]
    have up:0<fourthU m:=by unfold fourthU;have:=fourthW_pos m hm.1;positivity
    field_simp [up.ne'] <;> ring

theorem fourthGeneric_high_limit (t a:ℕ→ℕ)(b α:ℝ)(bp:0<b)(ap:0<α)
    (V:Tendsto (fourthGenericV t) atTop (𝓝 b))(H:Tendsto (fourthGenericH a) atTop (𝓝 α)):
    Tendsto (fun m:ℕ=>fourthPanelHighClip m (t m) (a m) (fourthPanelQ m)) atTop (𝓝 (1/(2*b*α^2))):=by
  let v:=fourthGenericV t
  let h:=fourthGenericH a
  let ν:=fun m:ℕ=>(fourthN m:ℝ)*fourthC m^5
  let f:=fun m:ℕ=>fourthPanelHighClip m (t m) (a m) (fourthPanelQ m)
  let g:=fun m:ℕ=>fourthPanelQ m/(2*v m*(h m)^2)
  let e:=fun m:ℕ=>fourthClipScaledError (fourthC m) (v m) (h m) (ν m) (fourthPanelQ m)
  have E:Tendsto e atTop (𝓝 0):=fourth_clip_scaled_limit fourthC v h ν fourthPanelQ b α bp ap fourthC_limit V H fourthN_scaled_limit fourthPanelQ_limit
  have G:Tendsto g atTop (𝓝 (1/(2*b*α^2))):=fourthPanelQ_limit.div (((tendsto_const_nhds (x:=(2:ℝ))).mul V).mul (H.pow 2)) (by positivity)
  have J:∀ᶠ m:ℕ in atTop,|f m-g m|≤e m:=by
    filter_upwards [fourth_generic_parameters t a b α bp ap V H,V.eventually_const_lt bp,H.eventually_const_lt ap] with m hm vm hpos
    let t0:=t m
    let a0:=a m
    let q:=fourthPanelQ m
    let c:=fourthC m
    have cp:0<c:=fourthC_pos m hm.1
    have qp:0<q:=by dsimp [q,fourthPanelQ];linarith only [hm.2.2.2.2.2.2.2.1]
    have tp:0<t0:=by dsimp [t0];omega
    have am:a0<m:=hm.2.2.2.1
    have tn:t0+fourthN m≤m:=hm.2.2.2.2.1
    have apositive:0<a0:=hm.2.2.1
    have Np:0<ν m:=by dsimp [ν];have Np:0<fourthN m:=hm.2.2.2.2.2.1;positivity
    have B:=fourthPanel_high_bound m t0 a0 (fourthN m) tp apositive am tn hm.2.2.2.2.2.2.2.2 q qp (c^2) (by positivity)
    dsimp only at B
    obtain ⟨_,_,_,M,T,A⟩:=fourthGeneric_normalized m hm.1 t a
    change (m:ℝ)=1/c^16 at M
    change (t0:ℝ)=v m/c^8 at T
    change (a0:ℝ)=h m/c^12 at A
    have Z:(fourthN m:ℝ)=ν m/c^5:=by dsimp [ν,c];field_simp [cp.ne']
    have Area:(q*(m:ℝ)/((t0:ℝ)*(a0:ℝ)))^2/(2*(q/(t0:ℝ)))=g m:=by
      dsimp [g];change _=q/(2*v m*(h m)^2)
      rw [M,T,A]
      field_simp [cp.ne',vm.ne',hpos.ne',qp.ne'] <;> ring
    rw [Area] at B
    change |f m-g m|≤e m
    apply B.trans_eq
    rw [M,T,A,Z]
    convert fourth_clip_scaled_identity c (v m) (h m) (ν m) q cp vm hpos Np using 1 <;> ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto (fun m=>g m-e m) atTop (𝓝 (1/(2*b*α^2))) by simpa using G.sub E) (show Tendsto (fun m=>g m+e m) atTop (𝓝 (1/(2*b*α^2))) by simpa using G.add E)
  · filter_upwards [J] with m hm
    have H:= (abs_le.mp hm).1
    linarith
  · filter_upwards [J] with m hm
    have H:= (abs_le.mp hm).2
    linarith

theorem fourthGeneric_clip_limit (t a:ℕ→ℕ)(b α:ℝ)(bp:0<b)(ap:0<α)
    (V:Tendsto (fourthGenericV t) atTop (𝓝 b))(H:Tendsto (fourthGenericH a) atTop (𝓝 α)):
    Tendsto (fun m:ℕ=>fourthPanelClip m (t m) (a m) (fourthPanelQ m)) atTop (𝓝 (1/(2*b*α^2))):=by
  simpa [fourthPanelClip] using (fourthGeneric_low_limit t a b α bp ap V H).add (fourthGeneric_high_limit t a b α bp ap V H)

#print axioms fourthGeneric_clip_limit
end
end HeterogeneousSure
end OrderValue
