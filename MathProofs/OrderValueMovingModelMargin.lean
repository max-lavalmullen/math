import MathProofs.OrderValueMovingJetTable
import MathProofs.OrderValueFixedPanelSequence
namespace OrderValue
open Filter Topology Set
noncomputable section
set_option maxHeartbeats 4000000

/-- A convergent direction and fourth finite-profile sequence inherits the
sharp first-order margin relative to the moving shoulder. -/
theorem moving_model_convergent_margin {n:ℕ}(D:ℕ→FDirection n)(d0:FDirection n)
    (e a:ℕ→ℝ)(g:ℕ→ℝ→ℝ)(L:Fin 19→ℝ)
    (h:∀ᶠ k in atTop,DirectionValid (D k) 5)
    (hv:∀ j,Tendsto (fun k=>D k j) atTop (𝓝 (d0 j)))
    (ha:Tendsto a atTop (𝓝 shoulderStar))
    (band:∀ᶠ k in atTop,53/100≤a k ∧ a k≤56/100)
    (ep:∀ᶠ k in atTop,0<e k)(et:Tendsto e atTop (𝓝 0))
    (gp:∀ᶠ k in atTop,FourthProfile (g k))
    (dlip:∀ᶠ k in atTop,StageLip (jointStageD (g k) (e k)))
    (gt:∀ j,Tendsto (fun k=>g k (fourPanel (movingA shoulderStar) (movingB shoulderStar) baseC j)) atTop (𝓝 (L j))):
    let A:=fun k=>movingCompactA (a k) (D k) (e k)
    let B:=fun k=>movingCompactB (a k) (D k) (e k)
    let C:=fun k=>compactC (D k) (e k)
    let E:=fun k=>jointStageD (g k) (e k)
    ∀ η>0,∀ᶠ k in atTop,0<r4F (A k) (B k) (C k) (E k) ∧
      jointMargin/jointR0-η≤(h4F (A k) (B k) (C k) (E k)/r4F (A k) (B k) (C k) (E k)-jointRho)/e k:=by
  dsimp only
  let A:=fun k=>movingCompactA (a k) (D k) (e k)
  let B:=fun k=>movingCompactB (a k) (D k) (e k)
  let C:=fun k=>compactC (D k) (e k)
  let E:=fun k=>jointStageD (g k) (e k)
  let H:=fun k=>h4F (A k) (B k) (C k) (E k)
  let R:=fun k=>r4F (A k) (B k) (C k) (E k)
  let Hb:=fun k=>h4F (movingA (a k)) (movingB (a k)) baseC baseD
  let Rb:=fun k=>r4F (movingA (a k)) (movingB (a k)) baseC baseD
  let s:=Real.sqrt (102:ℝ)
  let F:=fun k=>compactA s (D k) (e k)
  let G:=fun k=>compactB s (D k) (e k)
  let Hf:=fun k=>h4F (F k) (G k) (C k) (E k)
  let Rf:=fun k=>r4F (F k) (G k) (C k) (E k)
  have hd:=limit_direction_valid D d0 5 h hv
  obtain ⟨al,au⟩:=shoulder_star_band
  obtain ⟨JH,JR⟩:=moving_values_centered_jets D d0 5 e a shoulderStar g L h hd hv ha al au band ep et gp gt
  obtain ⟨FH,FR⟩:=moving_values_centered_jets D d0 5 e (fun _=>shoulderStar) shoulderStar g L h hd hv tendsto_const_nhds al au
    (Eventually.of_forall fun _=>⟨al,au⟩) ep et gp gt
  let dh:=mvJet45 d0 shoulderStar L
  let dr:=mvJet94 d0 shoulderStar L
  have E1 (k:ℕ):movingCompactA shoulderStar (D k) (e k)=F k:=(fixed_moving_compact_eq (D k) (e k)).1
  have E2 (k:ℕ):movingCompactB shoulderStar (D k) (e k)=G k:=(fixed_moving_compact_eq (D k) (e k)).2
  obtain ⟨h0,r0⟩:=moving_star_values
  have JH':CenteredJet e Hb H (jointRho*jointR0) dh:=by simpa only [Hb,H,A,B,C,E,h0,dh] using JH
  have JR':CenteredJet e Rb R jointR0 dr:=by simpa only [Rb,R,A,B,C,E,r0,dr] using JR
  have FH':CenteredJet e (fun _=>jointRho*jointR0) Hf (jointRho*jointR0) dh:=by
    simpa only [h0,E1,E2,Hf,C,E,dh] using FH
  have FR':CenteredJet e (fun _=>jointR0) Rf jointR0 dr:=by
    simpa only [r0,E1,E2,Rf,C,E,dr] using FR
  let dg:=dh-jointRho*dr
  have fgap:Tendsto (fun k=>(Hf k-jointRho*Rf k)/e k) atTop (𝓝 dg):=by
    have H:=FH'.delta.sub (FR'.delta.const_mul jointRho)
    refine H.congr' (Eventually.of_forall fun k=>?_ )
    dsimp;ring
  have mGap:Tendsto (fun k=>((H k-jointRho*R k)-(Hb k-jointRho*Rb k))/e k) atTop (𝓝 dg):=by
    have H:=JH'.delta.sub (JR'.delta.const_mul jointRho)
    refine H.congr' (Eventually.of_forall fun k=>?_ )
    dsimp;ring
  have Rlim:=JR'.actual ep et
  have Rflim:=FR'.actual ep et
  have fixed:=compact_sequence_margin D d0 5 e g h (by norm_num) hv ep et gp dlip
    (fixed_compact_panel_eventual D d0 5 e g h hd hv ep et gp dlip)
  have fixedlim:Tendsto (fun k=>(Hf k/Rf k-jointRho)/e k) atTop (𝓝 (dg/jointR0)):=by
    refine (fgap.div Rflim jointR0_pos.ne').congr' ?_
    filter_upwards [Rflim.eventually_const_lt jointR0_pos,ep] with k rk ek
    field_simp [rk.ne',ek.ne'] <;> ring
  have dg_ge:jointMargin≤dg:=by
    by_contra! hbad
    let η:ℝ:=(jointMargin-dg)/(2*jointR0)
    have ηp:0<η:=div_pos (sub_pos.mpr hbad) (mul_pos (by norm_num) jointR0_pos)
    have X:=fixed η ηp
    have B:jointMargin/jointR0-η>dg/jointR0:=by
      have H:jointMargin/jointR0-η-dg/jointR0=η:=by dsimp [η];field_simp [jointR0_pos.ne'];ring
      linarith only [H,ηp]
    have Y:∀ᶠ k in atTop,(Hf k/Rf k-jointRho)/e k<jointMargin/jointR0-η:=fixedlim.eventually_lt_const B
    obtain ⟨k,hk⟩:=(X.and Y).exists
    exact (not_lt_of_ge hk.1.2) hk.2
  apply ratio_from_sequence_gap e H R jointRho jointMargin jointR0 jointR0_pos ep _ Rlim
  intro η ηp
  filter_upwards [mGap.eventually_const_lt (show jointMargin-η<dg by linarith),band,ep] with k hgap ab ek
  have B:0≤Hb k-jointRho*Rb k:=moving_base_gap_nonneg (a k) ab.1 ab.2
  have H:(jointMargin-η)*e k<(H k-jointRho*R k)-(Hb k-jointRho*Rb k):=(lt_div_iff₀ ek).mp hgap
  exact (le_div_iff₀ ek).mpr (by linarith only [B,H])

/-- Bounded arbitrary directions and arbitrary changing fourth laws are
reduced to the convergent case using one finite product compactness step. -/
theorem moving_model_margin {n:ℕ}(D:ℕ→FDirection n)(Bnd:ℝ)
    (e a:ℕ→ℝ)(g:ℕ→ℝ→ℝ)
    (h:∀ᶠ k in atTop,DirectionValid (D k) 5)
    (hb:∀ᶠ k in atTop,∀ j,|D k j|≤Bnd)
    (ha:Tendsto a atTop (𝓝 shoulderStar))
    (band:∀ᶠ k in atTop,53/100≤a k ∧ a k≤56/100)
    (ep:∀ᶠ k in atTop,0<e k)(et:Tendsto e atTop (𝓝 0))
    (gp:∀ᶠ k in atTop,FourthProfile (g k))
    (dlip:∀ᶠ k in atTop,StageLip (jointStageD (g k) (e k))):
    let A:=fun k=>movingCompactA (a k) (D k) (e k)
    let B:=fun k=>movingCompactB (a k) (D k) (e k)
    let C:=fun k=>compactC (D k) (e k)
    let E:=fun k=>jointStageD (g k) (e k)
    ∀ η>0,∀ᶠ k in atTop,0<r4F (A k) (B k) (C k) (E k) ∧
      jointMargin/jointR0-η≤(h4F (A k) (B k) (C k) (E k)/r4F (A k) (B k) (C k) (E k)-jointRho)/e k:=by
  dsimp only
  let A:=fun k=>movingCompactA (a k) (D k) (e k)
  let B:=fun k=>movingCompactB (a k) (D k) (e k)
  let C:=fun k=>compactC (D k) (e k)
  let E:=fun k=>jointStageD (g k) (e k)
  intro η ηp
  by_contra! H
  have bad:∃ᶠ k in atTop,¬(0<r4F (A k) (B k) (C k) (E k) ∧
      jointMargin/jointR0-η≤(h4F (A k) (B k) (C k) (E k)/r4F (A k) (B k) (C k) (E k)-jointRho)/e k):=Filter.not_eventually.mp H
  let v:ℕ→Sum (DirIndex n) (Fin 19)→ℝ:=fun k j=>match j with
    | .inl j=>D k j
    | .inr j=>g k (fourPanel (movingA shoulderStar) (movingB shoulderStar) baseC j)
  obtain ⟨al,au⟩:=shoulder_star_band
  have p:=moving_panel_positive shoulderStar al au
  have vb:∀ᶠ k in atTop,∀ j,|v k j|≤max Bnd 1:=by
    filter_upwards [hb,gp] with k hk hg j
    cases j with
    | inl j=>exact (hk j).trans (le_max_left _ _)
    | inr j=>
      change |g k (fourPanel (movingA shoulderStar) (movingB shoulderStar) baseC j)|≤max Bnd 1
      rw [abs_of_nonneg (hg.2.2.2.1 _ (p j).le)]
      have U:g k (fourPanel (movingA shoulderStar) (movingB shoulderStar) baseC j)≤1:=by rw [←hg.2.1];exact hg.2.2.1 (p j).le
      exact U.trans (le_max_right _ _)
  have bad':∃ᶠ k in atTop,(∀ j,|v k j|≤max Bnd 1) ∧ ¬(0<r4F (A k) (B k) (C k) (E k) ∧
      jointMargin/jointR0-η≤(h4F (A k) (B k) (C k) (E k)/r4F (A k) (B k) (C k) (E k)-jointRho)/e k):=
    (bad.and_eventually vb).mono fun _ h=>⟨h.2,h.1⟩
  obtain ⟨φ,hφ,P⟩:=extraction_of_frequently_atTop bad'
  obtain ⟨d,ψ,hψ,lim,lim',_⟩:=finite_coordinate_subseq (fun k=>v (φ k)) (max Bnd 1) (fun k j=>(P k).1 j)
  let σ:=φ ∘ ψ
  have ht:Tendsto σ atTop atTop:=(hφ.comp hψ).tendsto_atTop
  let d0:FDirection n:=fun j=>d (.inl j)
  let L:Fin 19→ℝ:=fun j=>d (.inr j)
  have DH:∀ j,Tendsto (fun k=>D (σ k) j) atTop (𝓝 (d0 j)):=fun j=>lim' (.inl j)
  have GH:∀ j,Tendsto (fun k=>g (σ k) (fourPanel (movingA shoulderStar) (movingB shoulderStar) baseC j)) atTop (𝓝 (L j)):=fun j=>lim' (.inr j)
  have Res:=moving_model_convergent_margin (fun k=>D (σ k)) d0 (fun k=>e (σ k)) (fun k=>a (σ k)) (fun k=>g (σ k)) L
    (ht.eventually h) DH (ha.comp ht) (ht.eventually band) (ht.eventually ep) (et.comp ht) (ht.eventually gp) (ht.eventually dlip) GH η ηp
  obtain ⟨k,hk⟩:=Res.exists
  exact (P (ψ k)).2 hk

#print axioms moving_model_convergent_margin
#print axioms moving_model_margin
end
end OrderValue
