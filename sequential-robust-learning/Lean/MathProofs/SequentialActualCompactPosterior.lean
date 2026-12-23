import MathProofs.SequentialCompactPriorLimit

/-! Exact transport of normalized posterior ratios to the finite count and
Gaussian models in the manuscript. -/
open scoped Topology
open Filter Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

def compactKernelPosterior {A : ℝ} (μ : ProbabilityMeasure (StrengthInterval A))
    (s z u : ℝ) : ℝ :=
  (∫ a : StrengthInterval A, likelihoodKernel true a s z u ∂(μ : Measure _)) /
  (∫ a : StrengthInterval A, likelihoodKernel false a s z u ∂(μ : Measure _))

theorem gaussianKernel_marginal (a s z : ℝ) :
    gaussianMarginal a s z = phi z * likelihoodKernel false a s z 0 := by
  rw [likelihoodKernel,timeStrengthJet_atZero,timeStrengthJet_atZero]
  simp [gaussianStrengthJet,gaussianMarginal,mul_assoc]

theorem gaussianKernel_numerator (a s z : ℝ) :
    gaussianMarginal a s z * gaussianOracle a s z =
      phi z * likelihoodKernel true a s z 0 := by
  rw [gaussianKernel_marginal,likelihoodKernel,likelihoodKernel,timeStrengthJet_atZero,timeStrengthJet_atZero]
  simp only [Bool.false_eq_true,↓reduceIte,gaussianStrengthJet,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [gaussianOracle,Real.tanh_eq_sinh_div_cosh]
  have h : Real.cosh (a*Real.sqrt s*z) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  field_simp [h]
  ring

theorem compactKernel_denominator_pos {A : ℝ} (ν : ProbabilityMeasure (StrengthInterval A)) (s z : ℝ) :
    0 < ∫ a : StrengthInterval A, likelihoodKernel false a s z 0 ∂(ν : Measure _) := by
  letI : CompactSpace (StrengthInterval A) := isCompact_iff_compactSpace.mp isCompact_Icc
  have he (a : StrengthInterval A) : likelihoodKernel false a s z 0 =
      Real.exp (-((a:ℝ)^2*s)/2) * Real.cosh ((a:ℝ)*Real.sqrt s*z) := by
    rw [likelihoodKernel,timeStrengthJet_atZero,timeStrengthJet_atZero]
    simp [gaussianStrengthJet]
  have hc : Continuous (fun a : StrengthInterval A ↦ likelihoodKernel false a s z 0) := by
    simp_rw [he]
    fun_prop
  have hp (a : StrengthInterval A) : 0 < likelihoodKernel false a s z 0 := by
    rw [he]
    exact mul_pos (Real.exp_pos _) (Real.cosh_pos _)
  have hi := hc.integrable_of_hasCompactSupport (μ := (ν : Measure (StrengthInterval A)))
    (HasCompactSupport.of_compactSpace _)
  apply (integral_pos_iff_support_of_nonneg (fun a ↦ (hp a).le) hi).2
  rw [show Function.support (fun a : StrengthInterval A ↦ likelihoodKernel false a s z 0) = univ by
    ext a; simp [(hp a).ne']]
  simp

theorem compactKernelPosterior_tendsto {A : ℝ} {μ : ℕ → ProbabilityMeasure (StrengthInterval A)}
    {ν : ProbabilityMeasure (StrengthInterval A)} (hμ : Tendsto μ atTop (𝓝 ν))
    {t : ℕ → ℕ} {s : ℝ} {z : ℕ → ℝ} {z₀ : ℝ}
    (hs : Tendsto (fun T ↦ timeRatio T (t T)) atTop (𝓝 s))
    (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun T ↦ compactKernelPosterior (μ T) (timeRatio T (t T)) (z T) (localAccuracy T 1))
      atTop (𝓝 (compactKernelPosterior ν s z₀ 0)) :=
  (compactPrior_kernel_limit hμ hs hz true).div
    (compactPrior_kernel_limit hμ hs hz false) (compactKernel_denominator_pos ν s z₀).ne'

theorem compactKernelPosterior_eq_gaussian {A : ℝ} (ν : ProbabilityMeasure (StrengthInterval A))
    (s z : ℝ) :
    gaussianBayes (Measure.map (fun a : StrengthInterval A ↦ (a:ℝ)) (ν : Measure _)) s z =
      compactKernelPosterior ν s z 0 := by
  have hm : Measurable (fun a : StrengthInterval A ↦ (a:ℝ)) := measurable_subtype_coe
  rw [gaussianBayes,integral_map hm.aemeasurable
      (show AEStronglyMeasurable (fun a : ℝ ↦ gaussianMarginal a s z * gaussianOracle a s z) _ by
        exact (show Continuous (fun a : ℝ ↦ gaussianMarginal a s z * gaussianOracle a s z) by
          simp_rw [gaussianKernel_numerator,likelihoodKernel,timeStrengthJet_atZero]
          simp [gaussianStrengthJet]
          fun_prop).aestronglyMeasurable),
    integral_map hm.aemeasurable
      (show AEStronglyMeasurable (fun a : ℝ ↦ gaussianMarginal a s z) _ by
        exact (show Continuous _ by unfold gaussianMarginal; fun_prop).aestronglyMeasurable)]
  simp_rw [gaussianKernel_numerator,gaussianKernel_marginal,integral_const_mul]
  have hp : phi z ≠ 0 := by unfold phi; positivity
  exact mul_div_mul_left _ _ hp

theorem likelihoodKernel_eq_localMarginal {T : ℕ} (hT : T ≠ 0) (t : ℕ) (a z : ℝ) :
    likelihoodKernel false a (timeRatio T t) z (localAccuracy T 1) = localMarginalRatio T t a z := by
  rw [likelihoodKernel,timeStrengthJet_atFinite _ hT,timeStrengthJet_atFinite _ hT]
  rfl

theorem likelihoodKernel_eq_localNumerator {T : ℕ} (hT : T ≠ 0) (t : ℕ) (a z : ℝ) :
    likelihoodKernel true a (timeRatio T t) z (localAccuracy T 1) =
      localMarginalRatio T t a z * localOracle T t a z := by
  rw [likelihoodKernel,timeStrengthJet_atFinite _ hT,timeStrengthJet_atFinite _ hT]
  simp [finiteStrengthJet,localMarginalRatio,localOracle,Real.tanh_eq_sinh_div_cosh]
  have h : Real.cosh (localLogTilt T t a*z) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  field_simp [h]
  ring

theorem compactKernelPosterior_eq_finite {A : ℝ} (ν : ProbabilityMeasure (StrengthInterval A))
    {T t k : ℕ} (hT : T ≠ 0) (ht : 0 < t) (hk : k ≤ t)
    (ha : ∀ a : StrengthInterval A, |localAccuracy T a| < 1) :
    finiteBayes (Measure.map (fun a : StrengthInterval A ↦ localAccuracy T a) (ν : Measure _)) t k =
    compactKernelPosterior ν (timeRatio T t) (normalizedCount t k) (localAccuracy T 1) := by
  have hm : Measurable (fun a : StrengthInterval A ↦ localAccuracy T a) := by
    unfold localAccuracy
    fun_prop
  have hP : Continuous (fun a ↦ countProbability a t k) := by
    simp [countProbability,countLikelihood]
    fun_prop
  have hN : Continuous (fun a ↦ countLikelihood a t k true - countLikelihood a t k false) := by
    simp [countLikelihood]
    fun_prop
  have hO : Measurable (fun a ↦ countOracle a t k) := by
    have HD : Measurable (fun a ↦ 2 * (2 * countProbability a t k)) := by fun_prop
    simpa only [countOracle,countProbability,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
      hN.measurable.div HD
  rw [finiteBayes,integral_map hm.aemeasurable (hP.measurable.mul hO).aestronglyMeasurable,
    integral_map hm.aemeasurable hP.aestronglyMeasurable,compactKernelPosterior]
  have hF : 0 < fairCount t k := by
    rw [fairCount_formula t k hk]
    have hchoose : (0:ℝ) < (t.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
    positivity
  have hD (a : StrengthInterval A) : countProbability (localAccuracy T a) t k =
      fairCount t k * likelihoodKernel false a (timeRatio T t) (normalizedCount t k) (localAccuracy T 1) := by
    rw [likelihoodKernel_eq_localMarginal hT,local_countProbability_marginal ht hk (ha a)]
  have hNum (a : StrengthInterval A) :
      countProbability (localAccuracy T a) t k * countOracle (localAccuracy T a) t k =
      fairCount t k * likelihoodKernel true a (timeRatio T t) (normalizedCount t k) (localAccuracy T 1) := by
    rw [likelihoodKernel_eq_localNumerator hT,local_countProbability_marginal ht hk (ha a),
      local_countOracle_tanh ht hk (ha a),mul_assoc]
  simp_rw [hNum,hD,integral_const_mul]
  exact mul_div_mul_left _ _ hF.ne'

/-- At count sequences whose normalized observations approach z₀, the actual
finite Bayes reports converge to the actual Gaussian Bayes report for any
weakly converging compactly supported scaled priors. -/
theorem finiteBayes_compactPrior_gaussian_limit {A : ℝ}
    {μ : ℕ → ProbabilityMeasure (StrengthInterval A)} {ν : ProbabilityMeasure (StrengthInterval A)}
    (hμ : Tendsto μ atTop (𝓝 ν))
    {t k : ℕ → ℕ} {s z₀ : ℝ} (ht : Tendsto t atTop atTop) (hk : ∀ T, k T ≤ t T)
    (hs : Tendsto (fun T ↦ timeRatio T (t T)) atTop (𝓝 s))
    (hz : Tendsto (fun T ↦ normalizedCount (t T) (k T)) atTop (𝓝 z₀)) :
    Tendsto (fun T ↦ finiteBayes
      (Measure.map (fun a : StrengthInterval A ↦ localAccuracy T a) (μ T : Measure _)) (t T) (k T))
      atTop (𝓝 (gaussianBayes
        (Measure.map (fun a : StrengthInterval A ↦ (a:ℝ)) (ν : Measure _)) s z₀)) := by
  rw [compactKernelPosterior_eq_gaussian]
  refine (compactKernelPosterior_tendsto hμ hs hz).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_gt_atTop (0:ℕ)),
    localAccuracy_uniform_small A zero_lt_one] with T hT hdt hA
  apply (compactKernelPosterior_eq_finite (μ T) hT.ne' hdt (hk T) ?_).symm
  intro a
  exact hA _ (by rw [abs_of_nonneg a.2.1]; exact a.2.2)

#print axioms finiteBayes_compactPrior_gaussian_limit
#print axioms compactKernelPosterior_tendsto
#print axioms compactKernelPosterior_eq_gaussian
#print axioms compactKernelPosterior_eq_finite
end
end MathProofs.SequentialRobustLearning
