import MathProofs.OrderValueSharpGlobal.Core.ShoulderConverse
namespace SharpIntervals
open OrderValue OrderValueDyadic MeasureTheory Filter Topology
noncomputable section

theorem integral_shoulder_low_stage_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω→ℝ)
    (ix : Integrable X P) (px : ∀ᵐ x ∂P, 0≤X x) (t : ℝ) (t0 : 0≤t) :
    0 ≤ integralStage P X 0+t-integralStage P X t ∧
    integralStage P X 0+t-integralStage P X t≤max t 1*(∫ x,min (X x) 1 ∂P) := by
  have E (u : ℝ) : (∫ x,min (X x) u ∂P)=integralStage P X 0+u-integralStage P X u := by
    have eq : (fun x => min (X x) u)=(fun x => X x+u-max (X x) u) := by
      funext x; linarith only [min_add_max (X x) u]
    have H0 : integralStage P X 0=(∫ x,X x ∂P) := by
      unfold integralStage
      apply integral_congr_ae
      filter_upwards [px] with x h
      exact max_eq_left h
    rw [eq]
    change (∫ x,(X+fun _ : Ω => u) x-max (X x) u ∂P)=_
    rw [integral_sub (ix.add (integrable_const u)) (integrable_stage_max P ix u)]
    simp only [Pi.add_apply]
    rw [integral_add ix (integrable_const u),integral_const,←H0]
    have i1 : P.real Set.univ=1 := by simp [measureReal_def]
    rw [i1,one_smul]
    rfl
  have I (u : ℝ) : Integrable (fun x => min (X x) u) P := by
    have eq : (fun x => min (X x) u)=(fun x => X x+u-max (X x) u) := by
      funext x; linarith only [min_add_max (X x) u]
    rw [eq]
    exact (ix.add (integrable_const u)).sub (integrable_stage_max P ix u)
  rw [←E]
  constructor
  · exact integral_nonneg_of_ae (by filter_upwards [px] with x h; exact le_min h t0)
  · rw [←integral_const_mul]
    apply integral_mono_ae (I t) ((I 1).const_mul _)
    filter_upwards [px] with x h
    rcases le_total (X x) 1 with q|q
    · rw [min_eq_left q]
      have m := le_max_right t (1:ℝ)
      nlinarith only [min_le_left (X x) t,mul_nonneg (show 0≤max t 1-1 by linarith) h]
    · rw [min_eq_right q,mul_one]
      exact (min_le_right _ _).trans (le_max_left _ _)

theorem max_test_lip (c s t : ℝ) : |max s c-max t c|≤|s-t| := by
  have A : max s c≤max t c+|s-t| := max_le
    (by linarith only [le_max_left t c,le_abs_self (s-t)])
    (by linarith only [le_max_right t c,abs_nonneg (s-t)])
  have B : max t c≤max s c+|s-t| := max_le
    (by linarith only [le_max_left s c,neg_le_abs (s-t)])
    (by linarith only [le_max_right s c,abs_nonneg (s-t)])
  exact abs_le.2 ⟨by linarith only [B],by linarith only [A]⟩

theorem integral_shoulder_high_stage_bound {Γ : Type*} [MeasurableSpace Γ]
    (S : Measure Γ) [IsProbabilityMeasure S] (Z : Γ→ℝ)
    (iz : Integrable Z S) (t : ℝ) :
    |integralStage S Z t-max 1 t|≤∫ z,|Z z-1| ∂S := by
  have C : Integrable (fun _ : Γ => (1:ℝ)) S := integrable_const 1
  have E : integralStage S (fun _ : Γ => (1:ℝ)) t=max 1 t := by
    unfold integralStage
    rw [integral_const]
    have i1 : S.real Set.univ=1 := by simp [measureReal_def]
    rw [i1,one_smul]
  have u := integral_stageLE S iz C (e := ∫ z,|Z z-1| ∂S) le_rfl t t 0 le_rfl (by simp)
  have v := integral_stageLE S C iz (e := ∫ z,|Z z-1| ∂S)
    (by simp only [abs_sub_comm (1:ℝ)]; exact le_rfl) t t 0 le_rfl (by simp)
  rw [E] at u v
  exact abs_le.2 ⟨by linarith only [v],by linarith only [u]⟩

/-- Characterization by all fixed-threshold stop-loss transforms is
both necessary and sufficient. No convergence of low-offer first
moments to zero is assumed: its mean escapes. -/
theorem normalized_integrable_shoulder_stoploss_iff
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : ℕ→Ω→ℝ) (Y : ℕ→Ξ→ℝ) (Z : ℕ→Γ→ℝ)
    (hx : ∀ i, Measurable (X i)) (hy : ∀ i, Measurable (Y i)) (hz : ∀ i, Measurable (Z i))
    (ix : ∀ i, Integrable (X i) P) (iy : ∀ i, Integrable (Y i) Q) (iz : ∀ i, Integrable (Z i) S)
    (px : ∀ i, ∀ᵐ x ∂P, 0≤X i x) (py : ∀ i, ∀ᵐ y ∂Q, 0≤Y i y) (pz : ∀ i, ∀ᵐ z ∂S, 0≤Z i z)
    (hab : ∀ i, integralStage P (X i) 0 ≤ integralStage Q (Y i) 0)
    (hbc : ∀ i, integralStage Q (Y i) 0 ≤ integralStage S (Z i) 0)
    (hc : ∀ i, integralStage S (Z i) 0=1)
    (hR : ∀ i, 0<rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i)))
    (root : FlexibleCoverBox unit) :
    Tendsto (fun i => hF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))/
      rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i)))
      atTop (𝓝 ((267+4*Real.sqrt 102)/321)) ↔
    (∀ t≥0, Tendsto (fun i => integralStage P (X i) t) atTop (𝓝 (shoulderF t))) ∧
    (∀ t≥0, Tendsto (fun i => integralStage Q (Y i) t) atTop (𝓝 (shoulderG t))) ∧
    (∀ t≥0, Tendsto (fun i => integralStage S (Z i) t) atTop (𝓝 (shoulderJ t))) := by
  constructor
  · intro lim
    let R i:=rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))
    let H i:=hF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))
    let d i:= -(12*(R i-H i)-exactK*(3*H i))
    let a i:=integralStage P (X i) 0
    let b i:=integralStage Q (Y i) 0
    let c i:=1+a i/2
    let q i:=(b i-a i)/(c i-a i)
    let p i:=∫ x,min (X i x) 1 ∂P
    have D := normalized_integrable_gap_tendsto_zero P Q S X Y Z hx hy hz ix iy iz px py pz hab hbc hc hR root lim
    change (∀ i, 0≤d i) ∧ Tendsto d atTop (𝓝 0) at D
    have M := normalized_integrable_shoulder_mean_limits P Q S X Y Z hx hy hz ix iy iz px py pz hab hbc hc hR root lim
    change Tendsto a atTop (𝓝 optimalA) ∧ Tendsto b atTop (𝓝 (1-optimalA/2)) at M
    have near : ∀ᶠ i in atTop, d i < ((1:ℝ)/2^40)*(1/25)^2 :=
      (tendsto_order.1 D.2).2 _ (by positivity)
    have low (i : ℕ) : p i≤(2:ℝ)^40*d i := by
      have H := integral_shoulder_lowest_truncated P Q S (X i) (Y i) (Z i)
        (hx i) (hy i) (hz i) (ix i) (iy i) (iz i) (px i) (py i) (pz i) root (hab i) (hbc i) (hc i)
      rw [←integral_truncation_identity P (X i) (ix i) (px i)] at H
      exact H
    have p0 (i : ℕ) : 0≤p i := by
      apply integral_nonneg_of_ae
      filter_upwards [px i] with x q
      exact le_min q zero_le_one
    have pl : Tendsto p atTop (𝓝 0) := by
      apply squeeze_zero p0 low
      simpa only [mul_zero] using D.2.const_mul ((2:ℝ)^40)
    have cl : Tendsto c atTop (𝓝 (1+optimalA/2)) :=
      tendsto_const_nhds.add (M.1.div_const 2)
    have A := candidate_opt_interval
    change (542998588:ℝ)/1000000000≤optimalA ∧ optimalA≤542998590/1000000000 at A
    have ne : 1+optimalA/2-optimalA≠0 := by linarith only [A.2]
    have ql : Tendsto q atTop (𝓝 shoulderQStar) := by
      have T := (M.2.sub M.1).div (cl.sub M.1) ne
      rw [shoulder_qstar_eq] at T
      exact T
    refine ⟨?_,?_,?_⟩
    · intro t t0
      have E (i : ℕ) := integral_shoulder_low_stage_bound P (X i) (ix i) (px i) t t0
      have el : Tendsto (fun i => a i+t-integralStage P (X i) t) atTop (𝓝 0) :=
        squeeze_zero (fun i => (E i).1) (fun i => (E i).2)
          (by simpa only [mul_zero] using pl.const_mul (max t 1))
      have L := (M.1.add_const t).sub el
      change Tendsto (fun i => a i+t-(a i+t-integralStage P (X i) t)) atTop (𝓝 (optimalA+t-0)) at L
      simpa only [sub_sub_cancel,sub_zero,shoulderF] using L
    · intro t t0
      have fL : LipschitzWith 1 (fun s : ℝ => max s t) := LipschitzWith.of_dist_le_mul fun s r => by
        simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using max_test_lip t s r
      have fa : Tendsto (fun i => max (a i) t) atTop (𝓝 (max optimalA t)) :=
        (fL.continuous.tendsto _).comp M.1
      have fc : Tendsto (fun i => max (c i) t) atTop (𝓝 (max (1+optimalA/2) t)) :=
        (fL.continuous.tendsto _).comp cl
      have vlim : Tendsto (fun i => (1-q i)*max (a i) t+q i*max (c i) t) atTop
        (𝓝 (shoulderG t)) := ((tendsto_const_nhds.sub ql).mul fa).add (ql.mul fc)
      have el : Tendsto (fun i => 2*(789*(2:ℝ)^40+180)*d i) atTop (𝓝 0) :=
        by simpa only [mul_zero] using D.2.const_mul (2*(789*(2:ℝ)^40+180))
      apply shoulder_real_tendsto_of_eventual_error vlim el
      filter_upwards [near] with i n
      exact integral_shoulder_middle_test P Q S (X i) (Y i) (Z i)
        (hx i) (hy i) (hz i) (ix i) (iy i) (iz i) (px i) (py i) (pz i)
        (hab i) (hbc i) (hc i) root n (fun y => max y t) (max_test_lip t)
    · intro t t0
      have el : Tendsto (fun i => (541*(2:ℝ)^40+124)*d i) atTop (𝓝 0) :=
        by simpa only [mul_zero] using D.2.const_mul (541*(2:ℝ)^40+124)
      apply shoulder_real_tendsto_of_eventual_error (v := fun _ => max 1 t) tendsto_const_nhds el
      filter_upwards [near] with i n
      have E := integral_shoulder_highest_stage P Q S (X i) (Y i) (Z i)
        (hx i) (hy i) (hz i) (ix i) (iy i) (iz i) (px i) (py i) (pz i)
        (hab i) (hbc i) (hc i) root n
      have B := integral_shoulder_high_stage_bound S (Z i) (iz i) t
      rw [integral_shoulder_abs_deviation S (Z i) (iz i) (pz i) (hc i)] at B
      exact B.trans E
  · rintro ⟨lx,ly,lz⟩
    exact integral_shoulder_stoploss_converse P Q S X Y Z ix iy iz lx ly lz

#print axioms integral_shoulder_low_stage_bound
#print axioms max_test_lip
#print axioms integral_shoulder_high_stage_bound
#print axioms normalized_integrable_shoulder_stoploss_iff
end
end SharpIntervals
