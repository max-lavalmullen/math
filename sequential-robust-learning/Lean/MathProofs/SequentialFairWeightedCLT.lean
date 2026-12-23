import MathProofs.SequentialFairApproximation
import MathProofs.SequentialFairUniformIntegrability

/-! The standardized fair-count laws converge on the actual class of
locally uniformly moving tests with a common polynomial-exponential
envelope. This is the reference-law integration step, not a claim that
the manuscript's parameter convergence and saddle certificates are done. -/
open scoped Topology ENNReal NNReal
open MeasureTheory ProbabilityTheory Set Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem exists_expEnvelope_radius (A : ℝ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ 2*C * Real.exp ((A+1)^2/2-R) < ε := by
  let t := ε / (2*C+1)
  have ht : 0 < t := by dsimp [t]; positivity
  let R := max 1 ((A+1)^2/2 - Real.log t + 1)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨R,hR,?_⟩
  have h1 : (A+1)^2/2 - R ≤ Real.log t := by
    have := le_max_right (1:ℝ) ((A+1)^2/2 - Real.log t + 1)
    dsimp [R]
    linarith
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (show 0 ≤ 2*C by positivity)
  rw [Real.exp_log ht] at h2
  refine h2.trans_lt ?_
  dsimp [t]
  rw [← mul_div_assoc, div_lt_iff₀ (show 0 < 2*C+1 by positivity)]
  nlinarith

private theorem approx_integral_envelope {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : FairExponentialBound μ)
    {f : ℝ → ℝ} (hf : Continuous f) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hB : ∀ x, |f x| ≤ C*Real.exp (A*|x|))
    {g : SchwartzMap ℝ ℂ} {R ε : ℝ}
    (hg : ∀ x, ‖g x - (f x:ℂ)‖ ≤ ε + if R ≤ |x| then |f x| else 0) :
    ‖(∫ x, g x ∂μ) - (∫ x, (f x : ℂ) ∂μ)‖ ≤ ε + 2*C*Real.exp ((A+1)^2/2-R) := by
  let S := {x : ℝ | R ≤ |x|}
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_id.abs
  have hfi := expEnvelope_integrable hμ hf.measurable hA hC hB
  have hfc : Integrable (fun x ↦ (f x : ℂ)) μ := hfi.ofReal
  rw [← integral_sub g.integrable hfc]
  calc
    _ ≤ ∫ x, ‖g x - (f x : ℂ)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ε + S.indicator (fun y ↦ |f y|) x ∂μ := by
      apply integral_mono (g.integrable.sub hfc).norm
        ((integrable_const ε).add (hfi.abs.indicator hS))
      intro x
      change ‖g x - (f x : ℂ)‖ ≤ ε + S.indicator (fun y ↦ |f y|) x
      by_cases hx : R ≤ |x| <;> simpa [S,hx,Set.indicator] using hg x
    _ ≤ _ := by
      rw [integral_add (integrable_const ε) (hfi.abs.indicator hS),integral_const,
        measureReal_univ_eq_one,smul_eq_mul,one_mul,integral_indicator hS]
      exact add_le_add_left (expEnvelope_tail_bound hμ hf.measurable hA hC hB R) ε

theorem fairLaw_integral_expGrowth_complex {f : ℝ → ℝ} (hf : Continuous f)
    {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hB : ∀ x, |f x| ≤ C*Real.exp (A*|x|)) :
    Tendsto (fun t : ℕ ↦ ∫ x, (f x : ℂ) ∂fairLaw t) atTop
      (𝓝 (∫ x, (f x : ℂ) ∂gaussianReal 0 1)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR,ht⟩ := exists_expEnvelope_radius A hC (show 0 < ε/8 by positivity)
  obtain ⟨g,hg⟩ := exists_schwartz_approx_cutoff f hf hR (show 0 < ε/8 by positivity)
  have H := (Metric.tendsto_nhds.mp (fairLaw_integral_schwartz g)) (ε/4) (by positivity)
  filter_upwards [H] with t hbc
  have H₁ := approx_integral_envelope (fairLaw_exponentialBound t) hf hA hC hB hg
  have H₂ := approx_integral_envelope gaussianReal_exponentialBound hf hA hC hB hg
  let a := ∫ x, (f x : ℂ) ∂fairLaw t
  let b := ∫ x, g x ∂fairLaw t
  let c := ∫ x, g x ∂gaussianReal 0 1
  let d := ∫ x, (f x : ℂ) ∂gaussianReal 0 1
  change dist a d < ε
  have hab : dist a b ≤ ε/4 := by
    rw [dist_comm a b,dist_eq_norm]
    change _ ≤ _ at H₁
    linarith [H₁,ht]
  have hcd : dist c d ≤ ε/4 := by
    rw [dist_eq_norm]
    change _ ≤ _ at H₂
    linarith [H₂,ht]
  change dist b c < ε/4 at hbc
  linarith [dist_triangle a b d, dist_triangle b c d]

theorem fairLaw_integral_expGrowth {f : ℝ → ℝ} (hf : Continuous f)
    {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hB : ∀ x, |f x| ≤ C*Real.exp (A*|x|)) :
    Tendsto (fun t : ℕ ↦ ∫ x, f x ∂fairLaw t) atTop
      (𝓝 (∫ x, f x ∂gaussianReal 0 1)) := by
  have H := fairLaw_integral_expGrowth_complex hf hA hC hB
  simp_rw [integral_complex_ofReal] at H
  have J := Complex.continuous_re.continuousAt.tendsto.comp H
  simpa only [Function.comp_def,Complex.ofReal_re] using J

theorem fairLaw_integral_moving_expGrowth {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {f : ℝ → ℝ} (hf : Continuous f)
    {F : ℕ → ℝ → ℝ} (hF : ∀ t, Measurable (F t))
    {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hB : ∀ x, |f x| ≤ C*Real.exp (A*|x|))
    (hFB : ∀ᶠ t in atTop, ∀ x, |F t x| ≤ C*Real.exp (A*|x|))
    (hLoc : ∀ R : ℝ, ∀ ε > 0, ∀ᶠ t in atTop, ∀ x, |x| ≤ R → |F t x-f x| ≤ ε) :
    Tendsto (fun t : ℕ ↦ ∫ x, F t x ∂fairLaw (N t)) atTop
      (𝓝 (∫ x, f x ∂gaussianReal 0 1)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R,_,hR⟩ := exists_expEnvelope_radius A (show 0 ≤ 2*C by positivity)
    (show 0 < ε/4 by positivity)
  let S := {x : ℝ | R ≤ |x|}
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_id.abs
  have H := (Metric.tendsto_nhds.mp ((fairLaw_integral_expGrowth hf hA hC hB).comp hN)) (ε/4) (by positivity)
  filter_upwards [H, hLoc R (ε/4) (by positivity), hFB] with t ht hl htB
  let μ := fairLaw (N t)
  have hie := fairLaw_exponentialBound (N t)
  let u := fun x ↦ F t x-f x
  have hm : Measurable u := (hF t).sub hf.measurable
  have hu (x : ℝ) : |u x| ≤ (2*C)*Real.exp (A*|x|) :=
    (abs_sub _ _).trans (by linarith [htB x,hB x])
  have hi := expEnvelope_integrable hie hm hA (show 0 ≤ 2*C by positivity) hu
  have H₁ : ‖(∫ x, F t x ∂μ) - (∫ x, f x ∂μ)‖ ≤ ε/4 + 2*(2*C)*Real.exp ((A+1)^2/2-R) := by
    rw [← integral_sub (fairLaw_integrable (N t) _) (fairLaw_integrable (N t) _)]
    change ‖∫ x, u x ∂μ‖ ≤ _
    calc
      _ ≤ ∫ x, |u x| ∂μ := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm u
      _ ≤ ∫ x, ε/4 + S.indicator (fun y ↦ |u y|) x ∂μ := by
        apply integral_mono hi.abs ((integrable_const _).add (hi.abs.indicator hS))
        intro x
        change |u x| ≤ ε/4 + S.indicator (fun y ↦ |u y|) x
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx]; linarith
        · rw [indicator_of_notMem hx,add_zero]
          exact hl x (le_of_lt (lt_of_not_ge hx))
      _ ≤ _ := by
        rw [integral_add (integrable_const (ε/4)) (hi.abs.indicator hS),integral_const,
          measureReal_univ_eq_one,smul_eq_mul,one_mul,integral_indicator hS]
        exact add_le_add_left (expEnvelope_tail_bound hie hm hA (by positivity) hu R) _
  let a := ∫ x, F t x ∂μ
  let b := ∫ x, f x ∂μ
  let c := ∫ x, f x ∂gaussianReal 0 1
  change dist a c < ε
  have h₁ : dist a b ≤ ε/4 + 2*(2*C)*Real.exp ((A+1)^2/2-R) := by
    rw [dist_eq_norm]; exact H₁
  change dist b c < ε/4 at ht
  linarith [dist_triangle a b c]

#print axioms fairLaw_integral_expGrowth
#print axioms fairLaw_integral_moving_expGrowth
end
end MathProofs.SequentialRobustLearning
