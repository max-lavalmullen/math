import MathProofs.OrderValueActiveSecondOrder.FourthOrderPanelSums
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

def fourthPanelT (b s:ℝ)(m:ℕ):ℕ:=fourthT b s (fourthW m)
def fourthPanelA (α:ℝ)(m:ℕ):ℕ:=refinedA α (fourthW m)
def fourthPanelV (b s:ℝ)(m:ℕ):ℝ:=fourthV b s (fourthW m)
def fourthPanelH (α:ℝ)(m:ℕ):ℝ:=refinedQ α (fourthW m)
def fourthPanelQ (m:ℕ):ℝ:=1-fourthU m^8

theorem fourthPanelQ_limit:Tendsto fourthPanelQ atTop (𝓝 1):=by
  simpa [fourthPanelQ] using (tendsto_const_nhds (x:=(1:ℝ))).sub (fourthU_limit.pow 8)

theorem fourthPanel_normalized (m:ℕ)(mp:0<m)(b s α:ℝ):
    let u:=fourthU m
    let c:=fourthC m
    let v:=fourthPanelV b s m
    let h:=fourthPanelH α m
    (m:ℝ)=1/u^4 ∧ (fourthPanelT b s m:ℝ)=v/u^2 ∧ (fourthPanelA α m:ℝ)=h/u^3 ∧
    (m:ℝ)=1/c^16 ∧ (fourthPanelT b s m:ℝ)=v/c^8 ∧ (fourthPanelA α m:ℝ)=h/c^12:=by
  dsimp only
  have wp:=fourthW_pos m mp
  have cp:=fourthC_pos m mp
  have M:(m:ℝ)=1/fourthU m^4:=by unfold fourthU;rw [inv_pow,one_div,inv_inv,fourthW_pow]
  have T:(fourthPanelT b s m:ℝ)=fourthPanelV b s m/fourthU m^2:=by
    unfold fourthPanelT fourthPanelV fourthV fourthU;field_simp [wp.ne']
  have A:(fourthPanelA α m:ℝ)=fourthPanelH α m/fourthU m^3:=by
    unfold fourthPanelA fourthPanelH refinedQ fourthU;field_simp [wp.ne']
  exact ⟨M,T,A,by rw [M,←fourthC_pow m];ring,by rw [T,←fourthC_pow m];ring,by rw [A,←fourthC_pow m];ring⟩

theorem fourthPanel_low_limit (b α s:ℝ)(bp:0<b)(ap:0<α)(s0:0≤s):
    Tendsto (fun m:ℕ=>fourthPanelLowClip m (fourthPanelT b s m) (fourthPanelA α m) (fourthPanelQ m)) atTop (𝓝 0):=by
  have V: Tendsto (fourthPanelV b s) atTop (𝓝 b):=(fourth_V_limit b s bp s0).comp fourthW_grows
  have H: Tendsto (fourthPanelH α) atTop (𝓝 α):=(refined_parameter_limits b α bp ap).2.2.2.comp fourthW_grows
  have F:Tendsto (fun m=>fourthPanelQ m*fourthU m^2/fourthPanelV b s m+fourthPanelH α m*fourthU m) atTop (𝓝 0):=by
    simpa using ((fourthPanelQ_limit.mul (fourthU_limit.pow 2)).div V bp.ne').add (H.mul fourthU_limit)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds F
  · filter_upwards [fourth_parameters_eventually b α s bp ap s0] with m hm
    dsimp only at hm
    have E:=fourthPanel_low_bound m (fourthPanelT b s m) (fourthPanelA α m) (by unfold fourthPanelT;omega)
      (by unfold fourthPanelT at *;omega) (by exact hm.2.2.2.1) (fourthPanelQ m) (by unfold fourthPanelQ;linarith only [hm.2.2.2.2.2.2.2.1])
    exact E.1
  · filter_upwards [fourth_parameters_eventually b α s bp ap s0] with m hm
    dsimp only at hm
    have E:=fourthPanel_low_bound m (fourthPanelT b s m) (fourthPanelA α m) (by unfold fourthPanelT;omega)
      (by unfold fourthPanelT at *;omega) hm.2.2.2.1 (fourthPanelQ m) (by unfold fourthPanelQ;linarith only [hm.2.2.2.2.2.2.2.1])
    obtain ⟨M,T,A,_,_,_⟩:=fourthPanel_normalized m hm.1 b s α
    apply E.2.trans_eq
    rw [T,A,M]
    have up:0<fourthU m:=by unfold fourthU;have:=fourthW_pos m hm.1;positivity
    field_simp [up.ne'] <;> ring

theorem fourthPanel_high_limit (b α s:ℝ)(bp:0<b)(ap:0<α)(s0:0≤s):
    Tendsto (fun m:ℕ=>fourthPanelHighClip m (fourthPanelT b s m) (fourthPanelA α m) (fourthPanelQ m)) atTop (𝓝 (1/(2*b*α^2))):=by
  let v:=fourthPanelV b s
  let h:=fourthPanelH α
  let ν:=fun m:ℕ=>(fourthN m:ℝ)*fourthC m^5
  let f:=fun m:ℕ=>fourthPanelHighClip m (fourthPanelT b s m) (fourthPanelA α m) (fourthPanelQ m)
  let g:=fun m:ℕ=>fourthPanelQ m/(2*v m*(h m)^2)
  let e:=fun m:ℕ=>fourthClipScaledError (fourthC m) (v m) (h m) (ν m) (fourthPanelQ m)
  have V:Tendsto v atTop (𝓝 b):=(fourth_V_limit b s bp s0).comp fourthW_grows
  have H:Tendsto h atTop (𝓝 α):=(refined_parameter_limits b α bp ap).2.2.2.comp fourthW_grows
  have E:Tendsto e atTop (𝓝 0):=fourth_clip_scaled_limit fourthC v h ν fourthPanelQ b α bp ap fourthC_limit V H fourthN_scaled_limit fourthPanelQ_limit
  have G:Tendsto g atTop (𝓝 (1/(2*b*α^2))):=fourthPanelQ_limit.div (((tendsto_const_nhds (x:=(2:ℝ))).mul V).mul (H.pow 2)) (by positivity)
  have J:∀ᶠ m:ℕ in atTop,|f m-g m|≤e m:=by
    filter_upwards [fourth_parameters_eventually b α s bp ap s0,V.eventually_const_lt bp,H.eventually_const_lt ap] with m hm vm hpos
    dsimp only at hm
    let t:=fourthPanelT b s m
    let a:=fourthPanelA α m
    let q:=fourthPanelQ m
    let c:=fourthC m
    have cp:0<c:=fourthC_pos m hm.1
    have qp:0<q:=by dsimp [q,fourthPanelQ];linarith only [hm.2.2.2.2.2.2.2.1]
    have tp:0<t:=by dsimp [t,fourthPanelT];omega
    have am:a<m:=hm.2.2.2.1
    have tn:t+fourthN m≤m:=hm.2.2.2.2.1
    have apositive:0<a:=hm.2.2.1
    have Np:0<ν m:=by dsimp [ν];have Np:0<fourthN m:=hm.2.2.2.2.2.1;positivity
    have B:=fourthPanel_high_bound m t a (fourthN m) tp apositive am tn hm.2.2.2.2.2.2.2.2 q qp (c^2) (by positivity)
    dsimp only at B
    obtain ⟨_,_,_,M,T,A⟩:=fourthPanel_normalized m hm.1 b s α
    change (m:ℝ)=1/c^16 at M
    change (t:ℝ)=v m/c^8 at T
    change (a:ℝ)=h m/c^12 at A
    have Z:(fourthN m:ℝ)=ν m/c^5:=by dsimp [ν,c];field_simp [cp.ne']
    have Area:(q*(m:ℝ)/((t:ℝ)*(a:ℝ)))^2/(2*(q/(t:ℝ)))=g m:=by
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

theorem fourthPanel_clip_limit (b α s:ℝ)(bp:0<b)(ap:0<α)(s0:0≤s):
    Tendsto (fun m:ℕ=>fourthPanelClip m (fourthPanelT b s m) (fourthPanelA α m) (fourthPanelQ m)) atTop (𝓝 (1/(2*b*α^2))):=by
  simpa [fourthPanelClip] using (fourthPanel_low_limit b α s bp ap s0).add (fourthPanel_high_limit b α s bp ap s0)

#print axioms fourthPanel_normalized
#print axioms fourthPanel_low_limit
#print axioms fourthPanel_high_limit
#print axioms fourthPanel_clip_limit
end
end HeterogeneousSure
end OrderValue
