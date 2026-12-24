import MathProofs.OrderValueCompactAbstractTransfer
import MathProofs.OrderValueScaledValueTransfer
namespace OrderValue
open Set Filter Topology Finset
noncomputable section

theorem abstract_direction_lip_eventual {n:ℕ}(D:FDirection n)(K s:ℝ)(h:DirectionValid D K)
    (e:ℕ→ℝ)(ep:∀ᶠ k in atTop,0<e k)(et:Tendsto e atTop (𝓝 0))(q0:0<jQ s)(q1:jQ s<1):
    ∀ᶠ k in atTop,StageLip (abstractA s D (e k)) ∧ StageLip (abstractB s D (e k)) ∧ StageLip (abstractC D (e k)):=by
  have E:Tendsto (fun k=>e k^2) atTop (𝓝 0):=by simpa using et.pow 2
  have W (i:Fin 3):Tendsto (fun k=>e k*dLam D i) atTop (𝓝 0):=by simpa using et.mul_const (dLam D i)
  have Q:Tendsto (fun k=>jQ s+e k*dDq D) atTop (𝓝 (jQ s)):=by simpa using (et.mul_const (dDq D)).const_add (jQ s)
  have U (i:Fin 3)(z:ℝ)(zp:0≤z):=finiteExcess_properties (dOffW D i) (dOffX D i) z (h.offW_nonneg i) zp
  obtain ⟨_,A0,_,_,U0⟩:=U 0 0 (by norm_num)
  obtain ⟨_,A1,_,_,U1⟩:=U 1 (dZB D) h.zB_nonneg
  obtain ⟨_,A2,_,_,U2⟩:=U 2 (dZC D) h.zC_nonneg
  have L (i:Fin 4):=signedProfile_lip (dRegW D i) (dRegX D i) (h.regW_nonneg i) (h.regW_mass i)
  filter_upwards [ep,E.eventually_lt_const (show (0:ℝ)<1 by norm_num),
    (W 0).eventually_lt_const (show (0:ℝ)<1 by norm_num),
    (W 1).eventually_lt_const (show (0:ℝ)<1 by norm_num),
    (W 2).eventually_lt_const (show (0:ℝ)<1 by norm_num),
    Q.eventually_const_lt q0,Q.eventually_lt_const q1] with k ek ek2 l0 l1 l2 qk0 qk1
  refine ⟨?_,?_,?_⟩
  · exact abstract_mix_stage_lip _ _ _ _ (abstract_low_shift_lip s _ (e k) (fun u=>u^2) (dProf D 0) ek (sq_pos_of_pos ek) ek2.le (L 0))
      ek.le (direction_lambda_nonneg h 0) l0.le A0 U0
  · exact abstract_mix_stage_lip _ _ _ _ (abstract_middle_spread_lip s _ _ (dProf D 1) (dProf D 2) ek qk0.le qk1.le (L 1) (L 2))
      ek.le (direction_lambda_nonneg h 1) l1.le A1 U1
  · exact abstract_mix_stage_lip _ _ _ _ (abstract_spread_stage_lip 1 (dProf D 3) (e k) ek (L 3))
      ek.le (direction_lambda_nonneg h 2) l2.le A2 U2

/-- All convergent finite direction sequences, with entirely arbitrary
fourth profiles, inherit the sharp first-order margin. The panel bound
is retained explicitly here for composition with compactified grids. -/
theorem compact_sequence_margin {n:ℕ}(D:ℕ→FDirection n)(d:FDirection n)(K:ℝ)(e:ℕ→ℝ)(g:ℕ→ℝ→ℝ)
    (h:∀ᶠ k in atTop,DirectionValid (D k) K)(Kp:0≤K)
    (hv:∀ j,Tendsto (fun k=>D k j) atTop (𝓝 (d j)))
    (ep:∀ᶠ k in atTop,0<e k)(et:Tendsto e atTop (𝓝 0))
    (gp:∀ᶠ k in atTop,FourthProfile (g k))
    (dlip:∀ᶠ k in atTop,StageLip (jointStageD (g k) (e k))):
    let s:=Real.sqrt (102:ℝ)
    let A:=fun k=>compactA s (D k) (e k)
    let B:=fun k=>compactB s (D k) (e k)
    let C:=fun k=>compactC (D k) (e k)
    let E:=fun k=>jointStageD (g k) (e k)
    (∀ᶠ k in atTop,∀ i:Fin 19,
       fourPanel (B k) (C k) (E k) i∈Icc (0:ℝ) K ∧
       fourPanel (A k) (C k) (E k) i∈Icc (0:ℝ) K ∧
       fourPanel (A k) (B k) (E k) i∈Icc (0:ℝ) K)→
    ∀ η>0,∀ᶠ k in atTop,
      0<r4F (A k) (B k) (C k) (E k) ∧ jointMargin/jointR0-η≤
       (h4F (A k) (B k) (C k) (E k)/r4F (A k) (B k) (C k) (E k)-jointRho)/e k:=by
  dsimp only
  let s:=Real.sqrt (102:ℝ)
  let A:=fun k=>compactA s (D k) (e k)
  let B:=fun k=>compactB s (D k) (e k)
  let C:=fun k=>compactC (D k) (e k)
  let E:=fun k=>jointStageD (g k) (e k)
  intro panel
  have hd:=limit_direction_valid D d K h hv
  have hr:s^2=102:=Real.sq_sqrt (by norm_num)
  have ss:0≤s:=Real.sqrt_nonneg _
  have sl:10<s:=by by_contra! h;nlinarith only [hr,h,ss,mul_nonneg ss (show 0≤10-s by linarith)]
  have su:s<11:=by by_contra! h;nlinarith only [hr,h,ss,mul_nonneg ss (show 0≤s-11 by linarith)]
  have ap:0<jLo s:=by unfold jLo;linarith
  have q0:0<jQ s:=by unfold jQ;linarith
  have q1:jQ s<1:=by unfold jQ;linarith
  obtain ⟨a0,b0,c0⟩:=compact_directions_scaledClose D d e s K h hd Kp hv ep et q0 q1
  obtain ⟨a1,b1,c1⟩:=compact_abstract_scaledClose d K s e hd Kp ap ep et
  let A':=fun k=>abstractA s d (e k)
  let B':=fun k=>abstractB s d (e k)
  let C':=fun k=>abstractC d (e k)
  have S:=abstract_direction_lip_eventual d K s hd e ep et q0 q1
  have lip:∀ᶠ k in atTop,StageLip (A' k) ∧ StageLip (B' k) ∧ StageLip (C' k) ∧ StageLip (E k):=by
    filter_upwards [S,dlip] with k h h'
    exact ⟨h.1,h.2.1,h.2.2,h'⟩
  let H:=fun k=>h4F (A k) (B k) (C k) (E k)
  let R:=fun k=>r4F (A k) (B k) (C k) (E k)
  let H':=fun k=>h4F (A' k) (B' k) (C' k) (E k)
  let R':=fun k=>r4F (A' k) (B' k) (C' k) (E k)
  have close:∀ δ>0,∀ᶠ k in atTop,|H' k-H k|≤e k*δ ∧ |R' k-R k|≤e k*δ:=
    scaled_four_value_transfer e K A B C A' B' C' E (ep.mono fun _ h=>h.le)
      (a0.trans a1) (b0.trans b1) (c0.trans c1) lip panel Kp
  obtain ⟨gap,rev,_⟩:=direction_abstract_uniform d K hd
  have et':Tendsto e atTop (𝓝[>] (0:ℝ)):=tendsto_nhdsWithin_iff.mpr ⟨et,ep⟩
  have gb:∀ η>0,∀ᶠ k in atTop,jointMargin-η≤(H' k-jointRho*R' k)/e k:=by
    intro η ηp
    filter_upwards [et'.eventually (gap η ηp),gp] with k h gk
    exact h (g k) gk
  have rb:Tendsto R' atTop (𝓝 jointR0):=by
    apply Metric.tendsto_nhds.mpr
    intro δ δp
    filter_upwards [et'.eventually (rev δ δp),gp] with k h gk
    simpa only [Real.dist_eq] using h (g k) gk
  exact ratio_from_sequence_gap e H R jointRho jointMargin jointR0 jointR0_pos ep
    (scaled_gap_transfer e jointRho jointMargin H R H' R' ep close gb)
    (scaled_revealed_transfer e R R' jointR0 et (fun δ δp=>(close δ δp).mono fun _ h=>h.2) rb)

#print axioms abstract_direction_lip_eventual
#print axioms compact_sequence_margin
end
end OrderValue
