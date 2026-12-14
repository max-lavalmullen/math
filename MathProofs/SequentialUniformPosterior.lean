import MathProofs.SequentialActualCompactPosterior
import Mathlib.Topology.Sequences

/-! Compact-observation uniformity of genuine posterior formulas for moving
compactly supported priors, with no ambient density convergence assumption. -/
open scoped Topology
open Filter Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem locallyUniform_of_moving_observation
    {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ {φ : ℕ → ℕ} {z : ℕ → ℝ} {z₀ : ℝ}, Tendsto φ atTop atTop →
      Tendsto z atTop (𝓝 z₀) → Tendsto (fun n ↦ F (φ n) (z n)) atTop (𝓝 (g z₀))) :
    ∀ R : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, |z| ≤ R → |F n z-g z| ≤ ε := by
  intro R ε hε
  by_contra H
  have hbad : ∃ᶠ n in atTop, ∃ z, |z| ≤ R ∧ ε < |F n z-g z| := by
    apply (not_eventually.mp H).mono
    intro n hn
    push_neg at hn
    exact hn
  obtain ⟨φ,hφ,hbadφ⟩ := extraction_of_frequently_atTop hbad
  choose z hZ hBad using hbadφ
  have hin n : z n ∈ Set.Icc (-R) R := abs_le.mp (hZ n)
  obtain ⟨z₀,_,ψ,hψ,hz⟩ := isCompact_Icc.tendsto_subseq hin
  have hφψ : Tendsto (φ ∘ ψ) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have H₁ := h hφψ hz
  have H₂ := hg.continuousAt.tendsto.comp hz
  have H₀ : Tendsto (fun n ↦ F (φ (ψ n)) (z (ψ n))-g (z (ψ n))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using H₁.sub H₂
  have hf := (Metric.tendsto_nhds.mp H₀ ε hε).exists
  obtain ⟨n,hn⟩ := hf
  rw [Real.dist_eq,sub_zero] at hn
  exact (hBad (ψ n)).not_gt hn

theorem compactKernelPosterior_param_limit {A : ℝ} {μ : ℕ → ProbabilityMeasure (StrengthInterval A)}
    {ν : ProbabilityMeasure (StrengthInterval A)} (hμ : Tendsto μ atTop (𝓝 ν))
    {q z u : ℕ → ℝ} {s z₀ : ℝ}
    (hs : Tendsto q atTop (𝓝 s)) (hz : Tendsto z atTop (𝓝 z₀)) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n ↦ compactKernelPosterior (μ n) (q n) (z n) (u n)) atTop
      (𝓝 (compactKernelPosterior ν s z₀ 0)) :=
  (compactPrior_kernel_param_limit hμ hs hz hu (by simp) true).div
    (compactPrior_kernel_param_limit hμ hs hz hu (by simp) false)
    (compactKernel_denominator_pos ν s z₀).ne'

theorem compactKernelPosterior_gaussian_continuous {A : ℝ}
    (ν : ProbabilityMeasure (StrengthInterval A)) (s : ℝ) :
    Continuous (fun z ↦ compactKernelPosterior ν s z 0) := by
  apply continuous_iff_seqContinuous.mpr
  intro z z₀ hz
  exact compactKernelPosterior_param_limit tendsto_const_nhds tendsto_const_nhds hz tendsto_const_nhds

theorem compactKernelPosterior_uniform {A : ℝ} {μ : ℕ → ProbabilityMeasure (StrengthInterval A)}
    {ν : ProbabilityMeasure (StrengthInterval A)} (hμ : Tendsto μ atTop (𝓝 ν))
    {q u : ℕ → ℝ} {s : ℝ} (hs : Tendsto q atTop (𝓝 s)) (hu : Tendsto u atTop (𝓝 0)) :
    ∀ R : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, |z| ≤ R →
      |compactKernelPosterior (μ n) (q n) z (u n)-compactKernelPosterior ν s z 0| ≤ ε := by
  apply locallyUniform_of_moving_observation (compactKernelPosterior_gaussian_continuous ν s)
  intro φ z z₀ hφ hz
  exact compactKernelPosterior_param_limit (hμ.comp hφ) (hs.comp hφ) hz (hu.comp hφ)

theorem compactKernelPosterior_measurable {A : ℝ}
    (ν : ProbabilityMeasure (StrengthInterval A)) (s u : ℝ) (h : |A*u| < 1) :
    Measurable (fun z ↦ compactKernelPosterior ν s z u) := by
  have hc (b : Bool) : Continuous (fun z ↦ ∫ a : StrengthInterval A,
      likelihoodKernel b a s z u ∂(ν : Measure _)) := by
    apply continuous_iff_seqContinuous.mpr
    intro z z₀ hz
    exact compactPrior_kernel_param_limit tendsto_const_nhds tendsto_const_nhds hz tendsto_const_nhds h b
  exact (hc true).measurable.div (hc false).measurable

theorem likelihoodKernel_integrable_strength {A : ℝ}
    (ν : ProbabilityMeasure (StrengthInterval A)) (s z u : ℝ) (h : |A*u| < 1) (b : Bool) :
    Integrable (fun a : StrengthInterval A ↦ likelihoodKernel b a s z u) (ν : Measure _) := by
  letI : CompactSpace (StrengthInterval A) := isCompact_iff_compactSpace.mp isCompact_Icc
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  apply continuous_iff_continuousAt.mpr
  intro a
  have hA : |(a:ℝ)| ≤ |A| := by rw [abs_of_nonneg a.2.1]; exact a.2.2.trans (le_abs_self A)
  have hA' : |(a:ℝ)*u| < 1 := by
    rw [abs_mul] at h ⊢
    exact (mul_le_mul_of_nonneg_right hA (abs_nonneg _)).trans_lt h
  exact ContinuousAt.comp (f := fun a : StrengthInterval A ↦ ((a:ℝ),s,z,u))
    (likelihoodKernel_contAt b ((a:ℝ),s,z,u) hA') (by fun_prop)

theorem compactKernelPosterior_abs_le {A : ℝ} (ν : ProbabilityMeasure (StrengthInterval A))
    (s z u : ℝ) (h : |A*u| < 1) : |compactKernelPosterior ν s z u| ≤ 1/2 := by
  have hp (a : StrengthInterval A) : 0 ≤ likelihoodKernel false a s z u := by
    unfold likelihoodKernel; simp only [Bool.false_eq_true,↓reduceIte]
    exact mul_nonneg (Real.exp_nonneg _) (Real.cosh_pos _).le
  have hb (a : StrengthInterval A) : |likelihoodKernel true a s z u| ≤ likelihoodKernel false a s z u/2 := by
    unfold likelihoodKernel
    simp only [Bool.false_eq_true,↓reduceIte,abs_mul,abs_div,abs_of_nonneg (Real.exp_nonneg _),abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
    have hC (v : ℝ) : |Real.sinh v| ≤ Real.cosh v := by
      apply abs_le.mpr
      refine ⟨?_,(Real.sinh_lt_cosh v).le⟩
      have hh := Real.sinh_lt_cosh (-v)
      rw [Real.sinh_neg,Real.cosh_neg] at hh
      linarith
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hC _) (show (0:ℝ) ≤ 2 by norm_num)) (Real.exp_nonneg _)
  have hi := likelihoodKernel_integrable_strength ν s z u h false
  have hj := likelihoodKernel_integrable_strength ν s z u h true
  have hInt := integral_mono hj.abs (hi.div_const 2) hb
  rw [integral_div] at hInt
  have hN := (abs_integral_le_integral_abs (f := fun a : StrengthInterval A ↦ likelihoodKernel true a s z u)).trans hInt
  have hD : 0 ≤ ∫ a : StrengthInterval A, likelihoodKernel false a s z u ∂(ν : Measure _) :=
    integral_nonneg hp
  unfold compactKernelPosterior
  rw [abs_div,abs_of_nonneg hD]
  rcases hD.lt_or_eq with hh|hh
  · apply (div_le_iff₀ hh).mpr
    linarith
  · rw [← hh,div_zero]
    norm_num

#print axioms compactKernelPosterior_uniform
#print axioms compactKernelPosterior_abs_le
end
end MathProofs.SequentialRobustLearning
