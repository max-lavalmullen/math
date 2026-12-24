import MathProofs.OrderValueUniformFourthRatio
import MathProofs.OrderValueStagePanelLimit
namespace OrderValue
open Set Filter Topology MeasureTheory
noncomputable section

/-- At each small e the fourth offer may have an entirely different integrable
nonnegative law of mean e. No convergence or uniform integrability of the
normalized fourth offer is required. The first three have fixed directional
mixture/spread families, including spreading the low regular zero atom. -/
theorem fourth_uniform_low_shift_actual {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X0 X1 X2:Ω→ℝ)(ix0:Integrable X0 P)(ix1:Integrable X1 P)(ix2:Integrable X2 P)
    (lam0 lam1 lam2:ℝ)(l0:0≤lam0)(l1:0≤lam1)(l2:0≤lam2)(da dq kap:ℝ)
    (p:ℝ→ℝ)(hp:RightJet p 0 kap)(pp:∀ᶠ e in 𝓝[>] (0:ℝ),0<p e)
    (Z0 ZL ZC ZH:Ω→ℝ)(iz0:Integrable Z0 P)(nz0:∀ᵐ w ∂P,0≤Z0 w)(izL:Integrable ZL P)(izC:Integrable ZC P)(izH:Integrable ZH P):
    let s:=Real.sqrt (102:ℝ)
    let A:=lowShiftMixA s da p (integralStage P Z0) (fun u=>lam0*fourthExcess P X0 u) lam0
    let B:=spreadMixB s dq (integralStage P ZL) (integralStage P ZC) (fun u=>lam1*fourthExcess P X1 u) lam1
    let C:=spreadMixC (integralStage P ZH) (fun u=>lam2*fourthExcess P X2 u) lam2
    (∀ η>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ g,FourthProfile g→
       jointMargin-η≤(h4F (A e) (B e) (C e) (jointStageD g e)-jointRho*r4F (A e) (B e) (C e) (jointStageD g e))/e) ∧
    (∀ δ>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ g,FourthProfile g→
       |r4F (A e) (B e) (C e) (jointStageD g e)-jointR0|<δ) ∧
    (∀ η>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ g,FourthProfile g→
       0<r4F (A e) (B e) (C e) (jointStageD g e) ∧
       jointMargin/jointR0-η≤(h4F (A e) (B e) (C e) (jointStageD g e)/
         r4F (A e) (B e) (C e) (jointStageD g e)-jointRho)/e):=by
  let s:=Real.sqrt (102:ℝ)
  let U0:=fun t=>lam0*fourthExcess P X0 t
  let U1:=fun t=>lam1*fourthExcess P X1 t
  let U2:=fun t=>lam2*fourthExcess P X2 t
  let p0:=integralStage P Z0
  let pL:=integralStage P ZL
  let pC:=integralStage P ZC
  let pH:=integralStage P ZH
  let dl:=∫ w,ZL w ∂P
  let dc:=∫ w,ZC w ∂P
  let dh:=∫ w,ZH w ∂P
  let A:=lowShiftMixA s da p p0 U0 lam0
  let B:=spreadMixB s dq pL pC U1 lam1
  let C:=spreadMixC pH U2 lam2
  obtain ⟨C0,A0,V0,N0,L0⟩:=mixture_excess_properties P X0 ix0 lam0 l0
  obtain ⟨C1,A1,V1,N1,L1⟩:=mixture_excess_properties P X1 ix1 lam1 l1
  obtain ⟨C2,A2,V2,N2,L2⟩:=mixture_excess_properties P X2 ix2 lam2 l2
  obtain ⟨cpL,tlL,trL,pmL,ptL⟩:=spread_profile_general P ZL izL
  obtain ⟨cpC,tlC,trC,pmC,ptC⟩:=spread_profile_general P ZC izC
  obtain ⟨cpH,tlH,trH,pmH,ptH⟩:=spread_profile_general P ZH izH
  obtain ⟨cp0,_,tr0,_,_⟩:=spread_profile_general P Z0 iz0
  obtain ⟨h0,m0,h01,h11,h10⟩:=lowShift_profile_zero_one P Z0 iz0 nz0
  have p00:0≤p0 0:=by change 0≤ integralStage P Z0 0; rw [h0];exact m0
  have p01:p0 0≤p0 1:=by change integralStage P Z0 0≤ integralStage P Z0 1;rw [h0];exact h01
  have p10:p0 1≤p0 0+1:=by change integralStage P Z0 1≤ integralStage P Z0 0+1;rw [h0];exact h10
  have fixed:∀ g,FourthProfile g→∃ d, jointMargin≤d ∧
      Tendsto (fun e=>(h4F (A e) (B e) (C e) (jointStageD g e)-jointRho*r4F (A e) (B e) (C e) (jointStageD g e))/e) (𝓝[>] (0:ℝ)) (𝓝 d) ∧
      Tendsto (fun e=>r4F (A e) (B e) (C e) (jointStageD g e)) (𝓝[>] (0:ℝ)) (𝓝 jointR0):=by
    intro g hg
    exact fourth_low_shift_right_gap g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2 U0 U1 U2 lam0 lam1 lam2 C0 C1 C2 A0 A1 A2 V0 V1 V2 N0 N1 N2 L0 L1 L2 da dl dc dq dh kap p p0 hp pp cp0 tr0 p00 p01 h11 p10 pL pC pH cpL cpC cpH tlL trL tlC trC tlH trH pmL ptL pmC ptC pmH ptH
  have lip:∀ᶠ e in 𝓝[>] (0:ℝ),StageLip (A e) ∧ StageLip (B e) ∧ StageLip (C e):=by
    filter_upwards [rate_eventual_law_parameters 1 (by norm_num) da dq lam0 lam1 lam2 kap l0 l1 l2 p hp pp] with e h
    rcases h with ⟨ep,pp',p1,_,_,_,q0,q1,l00,l01,l10,l11,l20,l21⟩
    exact ⟨low_shift_stage_lip_actual P Z0 X0 iz0 ix0 s da lam0 e p ep pp' p1.le l00 l01.le,
      middle_high_stage_lip_actual P ZL ZC ZH X1 X2 izL izC izH ix1 ix2 s dq lam1 lam2 e ep q0.le q1.le l10 l11.le l20 l21.le⟩
  have hr:s^2=102:=Real.sq_sqrt (by norm_num)
  have ss:0≤s:=Real.sqrt_nonneg _
  have sl:10<s:=by by_contra! h;nlinarith only [hr,h,ss,mul_nonneg ss (show 0≤10-s by linarith)]
  have su:s<11:=by by_contra! h;nlinarith only [hr,h,ss,mul_nonneg ss (show 0≤s-11 by linarith)]
  have ap:0<jLo s:=by unfold jLo;linarith
  have cp:0<jHi s:=by unfold jHi;linarith
  have q0:0<jQ s:=by unfold jQ;linarith
  have q1:jQ s<1:=by unfold jQ;linarith
  let F0:=fun t=>jLo s+t
  let F1:=jointStageB s 0 0 0 0
  let F2:=fun t:ℝ=>max 1 t
  have lim:∀ t,0≤t→Tendsto (fun e=>A e t) (𝓝[>] (0:ℝ)) (𝓝 (F0 t)) ∧
      Tendsto (fun e=>B e t) (𝓝[>] (0:ℝ)) (𝓝 (F1 t)) ∧
      Tendsto (fun e=>C e t) (𝓝[>] (0:ℝ)) (𝓝 (F2 t)):=by
    intro t ht
    exact shifting_stage_limits P Z0 ZL ZC ZH X0 X1 X2 iz0 izL izC izH ix0 ix1 ix2 s da dq lam0 lam1 lam2 kap ap p hp pp t ht
  have n0:∀ t,0≤t→0<F0 t:=by intro t ht;dsimp [F0];linarith
  have n1:∀ t,0≤t→0<F1 t:=by
    intro t ht
    dsimp [F1,jointStageB];simp only [zero_mul,add_zero]
    have a:0<max (jLo s) t:=ap.trans_le (le_max_left _ _)
    have b:0<max (jHi s) t:=cp.trans_le (le_max_left _ _)
    exact add_pos (mul_pos (sub_pos.mpr q1) a) (mul_pos q0 b)
  have n2:∀ t,0≤t→0<F2 t:=by intro t _;exact (show (0:ℝ)<1 by norm_num).trans_le (le_max_left _ _)
  obtain ⟨tp,tc⟩:=stage_panel_limit A B C F0 F1 F2 (lip.mono fun _ h=>h.1) (lip.mono fun _ h=>h.2.1) (lip.mono fun _ h=>h.2.2)
    (fun t ht=>(lim t ht).1) (fun t ht=>(lim t ht).2.1) (fun t ht=>(lim t ht).2.2) n0 n1 n2
  have hM:=fourth_uniform_margin A B C jointRho jointMargin lip _ tp tc (by
    intro g hg η hη
    obtain ⟨d,hd,h,_⟩:=fixed g hg
    exact (h.eventually_const_lt (show jointMargin-η<d by linarith)).mono fun _ h=>h.le)
  have posPanel:∀ᶠ e in 𝓝[>] (0:ℝ),∀ i,0≤fourPanel (A e) (B e) (C e) i:=
    eventually_all.mpr fun i=>((tc i).eventually_const_lt (tp i)).mono fun _ h=>h.le
  let f:ℝ→ℝ:=fun _=>1
  have fP:FourthProfile f:=by
    refine ⟨continuous_const,rfl,?_,?_,?_⟩
    · intro x y _;rfl
    · intro t _;norm_num [f]
    · exact convexOn_const _ (convex_univ)
  obtain ⟨_,_,_,rf⟩:=fixed f fP
  have rv:=fourth_uniform_revealed A B C jointR0 lip posPanel f fP rf
  refine ⟨hM,rv,?_⟩
  exact ratio_from_uniform_gap (fun e g=>h4F (A e) (B e) (C e) (jointStageD g e))
    (fun e g=>r4F (A e) (B e) (C e) (jointStageD g e)) jointRho jointMargin jointR0 jointR0_pos hM rv

/-- Every actual integrable nonnegative fourth offer of positive mean supplies
an admissible normalized profile. This is pointwise in the law, so the choice
of law may depend arbitrarily on the parameter. -/
theorem normalized_fourth_profile {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (Y:Ω→ℝ)(iy:Integrable Y P)(ny:∀ᵐ w ∂P,0≤Y w)(my:0<∫ w,Y w ∂P):
    FourthProfile (fun t=>fourthExcess P Y t/(∫ w,Y w ∂P)):=by
  obtain ⟨C,V,A,N,Z⟩:=fourth_normalized_excess_properties P Y iy ny my
  exact ⟨C,Z,A,fun t _=>N t,V⟩

/-- Identification with the stage function of a law whose mean is exactly e,
rather than only a fixed-shape rare mixture. -/
theorem arbitrary_fourth_mean_stage {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (Y:Ω→ℝ)(iy:Integrable Y P)(ny:∀ᵐ w ∂P,0≤Y w)(e:ℝ)(ep:0<e)(my:(∫ w,Y w ∂P)=e):
    ∃ g,FourthProfile g ∧ jointStageD g e=integralStage P Y:=by
  let g:=fun t=>fourthExcess P Y t/(∫ w,Y w ∂P)
  have mp:0<∫ w,Y w ∂P:=by rw [my];exact ep
  refine ⟨g,normalized_fourth_profile P Y iy ny mp,?_⟩
  funext t
  rw [fourth_excess_stage P Y iy]
  unfold jointStageD
  dsimp [g]
  rw [my]
  field_simp
  <;> ring

#print axioms arbitrary_fourth_mean_stage

#print axioms fourth_uniform_low_shift_actual
#print axioms normalized_fourth_profile
end
end OrderValue
