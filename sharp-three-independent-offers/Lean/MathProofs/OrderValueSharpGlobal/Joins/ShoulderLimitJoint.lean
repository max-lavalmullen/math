import MathProofs.OrderValueSharpGlobal.Core.ShoulderTail
import MathProofs.OrderValueSharpGlobal.Core.ShoulderIntegralLimits
namespace SharpIntervals
open OrderValue OrderValueDyadic MeasureTheory Filter Topology
noncomputable section

def shoulderQStar : ℝ := (23-2*Real.sqrt 102)/11

theorem shoulder_qstar_eq :
    ((1-optimalA/2)-optimalA)/(1+optimalA/2-optimalA)=shoulderQStar := by
  have K := candidate_k_interval
  change 1769950275/10000000000≤exactK ∧ exactK≤1769950277/10000000000 at K
  have d : 16-9*exactK≠0 := by linarith only [K.2]
  have A := candidate_opt_interval
  change (542998588:ℝ)/1000000000≤optimalA ∧ optimalA≤542998590/1000000000 at A
  have h : 1+optimalA/2-optimalA≠0 := by linarith only [A.2]
  apply (div_eq_iff h).mpr
  have R : (Real.sqrt (102:ℝ))^2=102 := Real.sq_sqrt (by norm_num)
  have Aeq : optimalA = (24-2*Real.sqrt 102)/7 := by
    unfold optimalA
    apply (div_eq_iff d).2
    unfold exactK
    nlinarith only [R]
  rw [Aeq]
  unfold shoulderQStar
  nlinarith only [R]

theorem shoulder_real_tendsto_of_eventual_error {u v e : ℕ→ℝ} {a : ℝ}
    (hv : Tendsto v atTop (𝓝 a)) (he : Tendsto e atTop (𝓝 0))
    (err : ∀ᶠ i in atTop, |u i-v i|≤e i) : Tendsto u atTop (𝓝 a) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N₁,h₁⟩ := Metric.tendsto_atTop.mp hv (ε/2) (by linarith)
  obtain ⟨N₂,h₂⟩ := Metric.tendsto_atTop.mp he (ε/2) (by linarith)
  obtain ⟨N₃,h₃⟩ := eventually_atTop.1 err
  refine ⟨max N₁ (max N₂ N₃),?_⟩
  intro i hi
  have V := h₁ i ((le_max_left _ _).trans hi)
  have E := h₂ i (((le_max_left _ _).trans (le_max_right _ _)).trans hi)
  have H := h₃ i (((le_max_right _ _).trans (le_max_right _ _)).trans hi)
  rw [Real.dist_eq,sub_zero] at E
  have Q : Dist.dist (u i) (v i)<ε/2 := by rw [Real.dist_eq]; linarith only [H,E,le_abs_self (e i)]
  linarith only [dist_triangle (u i) (v i) a,Q,V]

/-- At the sharp ratio the smallest offer has vanishing probability
above every positive threshold, but its positive mean escapes beyond
every fixed threshold at least one. -/
theorem normalized_integrable_shoulder_tail_limits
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
    (root : FlexibleCoverBox unit)
    (lim : Tendsto (fun i => hF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))/
      rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i)))
      atTop (𝓝 ((267+4*Real.sqrt 102)/321))) :
    (∀ T>0, Tendsto (fun i => shoulderTailProb P (X i) T) atTop (𝓝 0)) ∧
    (∀ T≥1, Tendsto (fun i => shoulderTailMean P (X i) T) atTop (𝓝 optimalA)) := by
  let R i:=rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))
  let H i:=hF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))
  let d i:= -(12*(R i-H i)-exactK*(3*H i))
  let a i:=integralStage P (X i) 0
  let p i:=∫ x,min (X i x) 1 ∂P
  have D := normalized_integrable_gap_tendsto_zero P Q S X Y Z hx hy hz ix iy iz px py pz hab hbc hc hR root lim
  change (∀ i, 0≤d i) ∧ Tendsto d atTop (𝓝 0) at D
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
  have al : Tendsto a atTop (𝓝 optimalA) :=
    (normalized_integrable_shoulder_mean_limits P Q S X Y Z hx hy hz ix iy iz px py pz hab hbc hc hR root lim).1
  constructor
  · intro T hT
    have h : 0<min T 1 := lt_min hT zero_lt_one
    have bound (i : ℕ) := shoulder_tail_prob_bound P (X i) (hx i) (ix i) (px i) T hT
    have G (i : ℕ) : shoulderTailProb P (X i) T≤p i/min T 1 :=
      (le_div_iff₀ h).2 (by simpa only [mul_comm] using (bound i).2)
    exact squeeze_zero (fun i => (bound i).1) G (by simpa only [zero_div] using pl.div_const (min T 1))
  · intro T hT
    have bound (i : ℕ) := shoulder_tail_mean_bound P (X i) (hx i) (ix i) (px i) T hT
    have E : Tendsto (fun i => a i-shoulderTailMean P (X i) T) atTop (𝓝 0) :=
      squeeze_zero (fun i => (bound i).1) (fun i => (bound i).2)
        (by simpa only [mul_zero] using pl.const_mul T)
    simpa only [sub_sub_cancel, sub_zero] using al.sub E

/-- All extremizing normalized triples converge jointly against bounded
separately 1-Lipschitz tests to the unique three-marginal shoulder law. -/
theorem normalized_integrable_shoulder_joint_limit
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
    (root : FlexibleCoverBox unit)
    (lim : Tendsto (fun i => hF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))/
      rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i)))
      atTop (𝓝 ((267+4*Real.sqrt 102)/321)))
    (f : ℝ→ℝ→ℝ→ℝ)
    (fx : ∀ s t y z, |f s y z-f t y z|≤|s-t|)
    (fy : ∀ x s t z, |f x s z-f x t z|≤|s-t|)
    (fz : ∀ x y s t, |f x y s-f x y t|≤|s-t|)
    (fb : ∀ x y z, |f x y z|≤1) :
    Tendsto (fun i => ∫ x, (∫ y,(∫ z,f (X i x) (Y i y) (Z i z) ∂S) ∂Q) ∂P)
      atTop (𝓝 ((1-shoulderQStar)*f 0 optimalA 1+shoulderQStar*f 0 (1+optimalA/2) 1)) := by
  let R i:=rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))
  let H i:=hF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))
  let d i:= -(12*(R i-H i)-exactK*(3*H i))
  let a i:=integralStage P (X i) 0
  let b i:=integralStage Q (Y i) 0
  let c i:=1+a i/2
  let q i:=(b i-a i)/(c i-a i)
  have D := normalized_integrable_gap_tendsto_zero P Q S X Y Z hx hy hz ix iy iz px py pz hab hbc hc hR root lim
  change (∀ i, 0≤d i) ∧ Tendsto d atTop (𝓝 0) at D
  have M := normalized_integrable_shoulder_mean_limits P Q S X Y Z hx hy hz ix iy iz px py pz hab hbc hc hR root lim
  change Tendsto a atTop (𝓝 optimalA) ∧ Tendsto b atTop (𝓝 (1-optimalA/2)) at M
  have cl : Tendsto c atTop (𝓝 (1+optimalA/2)) :=
    tendsto_const_nhds.add (M.1.div_const 2)
  have A := candidate_opt_interval
  change (542998588:ℝ)/1000000000≤optimalA ∧ optimalA≤542998590/1000000000 at A
  have ne : 1+optimalA/2-optimalA≠0 := by linarith only [A.2]
  have ql : Tendsto q atTop (𝓝 shoulderQStar) := by
    have T := (M.2.sub M.1).div (cl.sub M.1) ne
    rw [shoulder_qstar_eq] at T
    exact T
  have fL : LipschitzWith 1 (fun t => f 0 t 1) := LipschitzWith.of_dist_le_mul fun s t => by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using fy 0 s t 1
  have fa : Tendsto (fun i => f 0 (a i) 1) atTop (𝓝 (f 0 optimalA 1)) :=
    (fL.continuous.tendsto _).comp M.1
  have fc : Tendsto (fun i => f 0 (c i) 1) atTop (𝓝 (f 0 (1+optimalA/2) 1)) :=
    (fL.continuous.tendsto _).comp cl
  have vlim : Tendsto (fun i => (1-q i)*f 0 (a i) 1+q i*f 0 (c i) 1) atTop
    (𝓝 ((1-shoulderQStar)*f 0 optimalA 1+shoulderQStar*f 0 (1+optimalA/2) 1)) :=
      ((tendsto_const_nhds.sub ql).mul fa).add (ql.mul fc)
  have el : Tendsto (fun i => (2121*(2:ℝ)^40+484)*d i) atTop (𝓝 0) :=
    by simpa only [mul_zero] using D.2.const_mul (2121*(2:ℝ)^40+484)
  apply shoulder_real_tendsto_of_eventual_error vlim el
  have near : ∀ᶠ i in atTop, d i < ((1:ℝ)/2^40)*(1/25)^2 :=
    (tendsto_order.1 D.2).2 _ (by positivity)
  filter_upwards [near] with i n
  exact integral_shoulder_joint_quantitative P Q S (X i) (Y i) (Z i)
    (hx i) (hy i) (hz i) (ix i) (iy i) (iz i) (px i) (py i) (pz i)
    (hab i) (hbc i) (hc i) root n f fx fy fz fb

#print axioms shoulder_qstar_eq
#print axioms shoulder_real_tendsto_of_eventual_error
#print axioms normalized_integrable_shoulder_tail_limits
#print axioms normalized_integrable_shoulder_joint_limit
end
end SharpIntervals
