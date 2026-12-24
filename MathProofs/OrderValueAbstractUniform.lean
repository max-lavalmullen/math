import MathProofs.OrderValueAbstractTangentStage
import MathProofs.OrderValueUniformActual
namespace OrderValue
open Set Filter Topology
noncomputable section

theorem abstract_spread_jet_const (p:ℝ→ℝ)(cp:Continuous p)(x m t:ℝ)
    (tl:Tendsto p atBot (𝓝 m))(tr:Tendsto (fun u=>p u-u) atTop (𝓝 0)):
    ∃ d,RightJet (fun e=>spreadStage x p e t) (max x t) d:=by
  rcases lt_trichotomy t x with h|rfl|h
  · rw [max_eq_left h.le]
    exact ⟨_,rightJet_tail_spread_left tl (rightJet_const t) h⟩
  · rw [max_self]
    exact ⟨_,rightJet_spread_tie cp (rightJet_const t)⟩
  · rw [max_eq_right h.le]
    exact ⟨_,rightJet_tail_spread_right tr (rightJet_const t) h⟩

theorem abstract_low_normal_jet (p:ℝ→ℝ)(cp:Continuous p)(tr:Tendsto (fun u=>p u-u) atTop (𝓝 0))
    (t:ℝ)(tp:0≤t):∃ d,RightJet (fun e=>spreadStage 0 p e t) t d:=by
  rcases eq_or_lt_of_le tp with h|h
  · subst t
    exact ⟨_,rightJet_spread_tie cp (rightJet_const 0)⟩
  · exact ⟨_,rightJet_tail_spread_right tr (rightJet_const t) h⟩

/-- Abstract uniform version allowing constant escaped means in the scaled
contamination profiles, not only ordinary fixed laws. -/
theorem fourth_uniform_abstract_low_shift
    (U0 U1 U2:ℝ→ℝ)(lam0 lam1 lam2:ℝ)(l0:0≤lam0)(l1:0≤lam1)(l2:0≤lam2)
    (C0:Continuous U0)(C1:Continuous U1)(C2:Continuous U2)
    (A0:Antitone U0)(A1:Antitone U1)(A2:Antitone U2)
    (V0:ConvexOn ℝ (univ:Set ℝ) U0)(V1:ConvexOn ℝ (univ:Set ℝ) U1)(V2:ConvexOn ℝ (univ:Set ℝ) U2)
    (N0:∀ t,0≤U0 t)(N1:∀ t,0≤U1 t)(N2:∀ t,0≤U2 t)
    (L0:∀ x y:ℝ,x≤y→U0 x-U0 y≤lam0*(y-x))
    (L1:∀ x y:ℝ,x≤y→U1 x-U1 y≤lam1*(y-x))
    (L2:∀ x y:ℝ,x≤y→U2 x-U2 y≤lam2*(y-x))
    (da dl dc dq dh kap:ℝ)(p p0 pL pC pH:ℝ→ℝ)(hp:RightJet p 0 kap)
    (pp:∀ᶠ e in 𝓝[>] (0:ℝ),0<p e)
    (cp0:Continuous p0)(cpL:Continuous pL)(cpC:Continuous pC)(cpH:Continuous pH)
    (lp0:StageLip p0)(lpL:StageLip pL)(lpC:StageLip pC)(lpH:StageLip pH)
    (tr0:Tendsto (fun t=>p0 t-t) atTop (𝓝 0))
    (p00:0≤p0 0)(p01:p0 0≤p0 1)(h11:1≤p0 1)(p10:p0 1≤p0 0+1)
    (tlL:Tendsto pL atBot (𝓝 dl))(trL:Tendsto (fun t=>pL t-t) atTop (𝓝 0))
    (tlC:Tendsto pC atBot (𝓝 dc))(trC:Tendsto (fun t=>pC t-t) atTop (𝓝 0))
    (tlH:Tendsto pH atBot (𝓝 dh))(trH:Tendsto (fun t=>pH t-t) atTop (𝓝 0))
    (pmL:∀ t,dl≤pL t)(ptL:∀ t,t≤pL t)
    (pmC:∀ t,dc≤pC t)(ptC:∀ t,t≤pC t)
    (pmH:∀ t,dh≤pH t)(ptH:∀ t,t≤pH t):
    let s:=Real.sqrt (102:ℝ)
    let A:=lowShiftMixA s da p p0 U0 lam0
    let B:=spreadMixB s dq pL pC U1 lam1
    let C:=spreadMixC pH U2 lam2
    (∀ η>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ g,FourthProfile g→
       jointMargin-η≤(h4F (A e) (B e) (C e) (jointStageD g e)-jointRho*r4F (A e) (B e) (C e) (jointStageD g e))/e) ∧
    (∀ δ>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ g,FourthProfile g→
       |r4F (A e) (B e) (C e) (jointStageD g e)-jointR0|<δ) ∧
    (∀ η>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ g,FourthProfile g→
       0<r4F (A e) (B e) (C e) (jointStageD g e) ∧
       jointMargin/jointR0-η≤(h4F (A e) (B e) (C e) (jointStageD g e)/
         r4F (A e) (B e) (C e) (jointStageD g e)-jointRho)/e):=by
  let s:=Real.sqrt (102:ℝ)
  let A:=lowShiftMixA s da p p0 U0 lam0
  let B:=spreadMixB s dq pL pC U1 lam1
  let C:=spreadMixC pH U2 lam2
  have fixed:∀ g,FourthProfile g→∃ d, jointMargin≤d ∧
      Tendsto (fun e=>(h4F (A e) (B e) (C e) (jointStageD g e)-jointRho*r4F (A e) (B e) (C e) (jointStageD g e))/e) (𝓝[>] (0:ℝ)) (𝓝 d) ∧
      Tendsto (fun e=>r4F (A e) (B e) (C e) (jointStageD g e)) (𝓝[>] (0:ℝ)) (𝓝 jointR0):=by
    intro g hg
    exact fourth_low_shift_right_gap g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2 U0 U1 U2 lam0 lam1 lam2 C0 C1 C2 A0 A1 A2 V0 V1 V2 N0 N1 N2 L0 L1 L2 da dl dc dq dh kap p p0 hp pp cp0 tr0 p00 p01 h11 p10 pL pC pH cpL cpC cpH tlL trL tlC trC tlH trH pmL ptL pmC ptC pmH ptH
  have lip:∀ᶠ e in 𝓝[>] (0:ℝ),StageLip (A e) ∧ StageLip (B e) ∧ StageLip (C e):=by
    filter_upwards [rate_eventual_law_parameters 1 (by norm_num) da dq lam0 lam1 lam2 kap l0 l1 l2 p hp pp] with e h
    rcases h with ⟨ep,pp',p1,_,_,_,q0,q1,l00,l01,l10,l11,l20,l21⟩
    exact ⟨abstract_mix_stage_lip _ _ _ _ (abstract_low_shift_lip s da e p p0 ep pp' p1.le lp0) ep.le l0 l01.le A0 L0,
      abstract_mix_stage_lip _ _ _ _ (abstract_middle_spread_lip s dq e pL pC ep q0.le q1.le lpL lpC) ep.le l1 l11.le A1 L1,
      abstract_mix_stage_lip _ _ _ _ (abstract_spread_stage_lip 1 pH e ep lpH) ep.le l2 l21.le A2 L2⟩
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
    obtain ⟨d0,W0⟩:=abstract_low_normal_jet p0 cp0 tr0 t ht
    have K0:=rightJet_lowShift s da ap hp pp (rightJet_const t) W0
    refine ⟨(rightJet_mixStage (rightJet_const t) K0 C0 lam0).1,?_,?_⟩
    · obtain ⟨dL,WL⟩:=abstract_spread_jet_const pL cpL (jLo s) dl t tlL trL
      obtain ⟨dC,WC⟩:=abstract_spread_jet_const pC cpC (jHi s) dc t tlC trC
      have W:=rightJet_spreadB s dq WL WC
      have J:=(rightJet_mixStage (rightJet_const t) W C1 lam1).1
      simpa [jointStageB,F1] using J
    · obtain ⟨dH,WH⟩:=abstract_spread_jet_const pH cpH 1 dh t tlH trH
      exact (rightJet_mixStage (rightJet_const t) WH C2 lam2).1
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

#print axioms fourth_uniform_abstract_low_shift
end
end OrderValue
