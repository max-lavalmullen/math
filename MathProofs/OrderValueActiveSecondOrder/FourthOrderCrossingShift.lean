import MathProofs.OrderValueActiveSecondOrder.FourthOrderRankConcentration
import MathProofs.OrderValueActiveSecondOrder.FourthOrderProfileRigidity
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem fourth_minimal_crossing_overshoot (W:FourthGlobalProfile)(HQ:W.valid)
    (pre:∀ r:ℕ,1≤r → r<W.t → W.V r<1):0≤W.V W.t-1 ∧ W.V W.t-1≤W.p:=by
  obtain ⟨_,tp,tm,peq,_,veq,_,cross,_,_⟩:=HQ
  have E:W.V W.t=W.V (W.t-1)+W.p:=by
    rw [veq W.t tm,veq (W.t-1) (by omega),peq,show W.t=W.t-1+1 by omega,sum_range_succ]
    simp
  have L:W.V (W.t-1)≤1:=by
    by_cases H:W.t=1
    · rw [H,show 1-1=0 by omega,veq 0 (by omega),sum_range_zero];norm_num
    · exact (pre (W.t-1) (by omega) (by omega)).le
  exact ⟨by linarith only [cross],by linarith only [E,L]⟩

theorem fourth_profile_crossing_shift (Q:ℕ→FourthGlobalProfile)(b α:ℝ)(bp:0<b)(ap:0<α)(b2:b^2=2/5)(a2:α^2=b)
    (M:Tendsto (fun i=>(Q i).m) atTop atTop)
    (valid:∀ᶠ i in atTop,(Q i).valid)
    (P:Tendsto (fun i=>(Q i).pbar) atTop (𝓝 (1/b)))
    (Y:Tendsto (fun i=>(Q i).Ybar) atTop (𝓝 (1/α)))
    (B:Tendsto (fun i=>(Q i).Bbar) atTop (𝓝 0))
    (Cap:Tendsto (fun i=>(Q i).Mbar) atTop (𝓝 (1/b)))
    (T:Tendsto (fun i=>(Q i).Tbar) atTop (𝓝 b))
    (Tau:Tendsto (fun i=>(Q i).τ) atTop (𝓝 0))
    (sharp:Tendsto (fun i=>(2/5-(Q i).price-(2*b/5)*(Q i).u^2-(4/(5*α))*(Q i).u^3)/(Q i).u^4) atTop (𝓝 (-12/25)))
    (pre:∀ᶠ i in atTop,∀ r:ℕ,1≤r → r<(Q i).t → (Q i).V r<1):
    Tendsto (fun i=>(Q i).τ/(Q i).u) atTop (𝓝 (1/(b*α))) ∧
    Tendsto (fun i=>((Q i).Tbar-b)/(Q i).u) atTop (𝓝 (2/α)):=by
  obtain ⟨C,D,uniform⟩:=fourth_profile_family_rank_concentration Q b α bp ap b2 a2 M valid P Y B Cap T Tau sharp
  obtain ⟨Vlim,Hlim,_,_,_⟩:=fourth_family_normalized_limits Q b α bp ap a2 M valid P Y B
  obtain ⟨S1,S2⟩:=fourth_profile_family_rigidity Q b α bp ap b2 a2 M valid P Y B Cap T Tau sharp
  have U:=fourthU_limit.comp M
  have PU:Tendsto (fun i=>(Q i).p/(Q i).u) atTop (𝓝 0):=by
    apply (show Tendsto (fun i=>(Q i).pbar*(Q i).u) atTop (𝓝 0) by simpa using P.mul U).congr'
    filter_upwards [M.eventually_gt_atTop 0] with i mi
    have up:0<(Q i).u:=by unfold FourthGlobalProfile.u fourthU;have:=fourthW_pos (Q i).m mi;positivity
    unfold FourthGlobalProfile.pbar;field_simp [up.ne'];ring
  have O:Tendsto (fun i=>((Q i).V (Q i).t-1)/(Q i).u) atTop (𝓝 0):=by
    apply squeeze_zero' _ _ PU
    · filter_upwards [valid,pre] with i hi H
      have up:0<(Q i).u:=by unfold FourthGlobalProfile.u fourthU;have:=fourthW_pos (Q i).m hi.1;positivity
      exact div_nonneg (fourth_minimal_crossing_overshoot (Q i) hi H).1 up.le
    · filter_upwards [valid,pre] with i hi H
      have up:0<(Q i).u:=by unfold FourthGlobalProfile.u fourthU;have:=fourthW_pos (Q i).m hi.1;positivity
      exact div_le_div_of_nonneg_right (fourth_minimal_crossing_overshoot (Q i) hi H).2 up.le
  have TauL:Tendsto (fun i=>(Q i).τ/(Q i).u) atTop (𝓝 (1/(b*α))):=by
    apply (show Tendsto (fun i=>(Q i).DeltaRank (Q i).t/(Q i).u+((Q i).V (Q i).t-1)/(Q i).u) atTop (𝓝 (1/(b*α))) by simpa using D.add O).congr
    intro i;unfold FourthGlobalProfile.DeltaRank FourthGlobalProfile.τ;ring
  have shift0:Tendsto (fun i=>((Q i).v-b)/(Q i).u-(Q i).h/b) atTop (𝓝 0):=by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    have R:=Real.continuous_sqrt.continuousAt.tendsto.comp S1
    simpa [Function.comp_def,Real.sqrt_sq_eq_abs] using R
  have shiftlim:Tendsto (fun i=>((Q i).v-b)/(Q i).u) atTop (𝓝 (α/b)):=by
    apply (show Tendsto (fun i=>((Q i).v-b)/(Q i).u-(Q i).h/b+(Q i).h/b) atTop (𝓝 (α/b)) by simpa only [zero_add] using shift0.add (Hlim.div_const b)).congr
    intro i;ring
  have TL:=shiftlim.add (Vlim.mul TauL)
  have scalar:α/b+b*(1/(b*α))=2/α:=by rw [←a2];field_simp [ap.ne'];ring
  rw [scalar] at TL
  refine ⟨TauL,TL.congr' ?_⟩
  filter_upwards [valid] with i hi
  let W:=Q i
  have pp:0<W.p:=hi.2.2.2.2.2.2.2.2.1
  have up:0<W.u:=by unfold FourthGlobalProfile.u fourthU;have:=fourthW_pos W.m hi.1;positivity
  have ⟨Me,pE,YE⟩:=fourth_profile_scale W hi.1 pp
  have E:W.Tbar=W.v*(1+W.τ):=by
    unfold FourthGlobalProfile.Tbar FourthGlobalProfile.τ
    rw [pE]
    have vp:0<W.v:=one_div_pos.mpr (div_pos pp (sq_pos_of_pos up))
    field_simp [vp.ne'];ring
  change (W.v-b)/W.u+W.v*(W.τ/W.u)=(W.Tbar-b)/W.u
  rw [E];ring

#print axioms fourth_minimal_crossing_overshoot
#print axioms fourth_profile_crossing_shift
end
end HeterogeneousSure
end OrderValue
