import MathProofs.SequentialUniformTrialRisk
import MathProofs.SequentialFiniteValueLimit

/-! Weak convergence of actual training priors on a compact scaled interval
implies convergence of their exact Bayes values. A cluster point of optimal
priors therefore has the optimal limiting value. -/
open scoped Topology
open Filter Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

private theorem compact_integral_moving {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 ν)) {f : ℕ → X → ℝ} {g : X → ℝ} (hg : Continuous g)
    (hf : ∀ᶠ n in atTop, Continuous (f n))
    (hU : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |f n x-g x| < ε) :
    Tendsto (fun n ↦ ∫ x, f n x ∂(μ n : Measure X)) atTop
      (𝓝 (∫ x, g x ∂(ν : Measure X))) := by
  obtain ⟨K,hK⟩ := (isCompact_univ.image hg.abs).bddAbove
  have hB : ∀ x : X, |g x| ≤ K := fun x ↦ hK ⟨x,mem_univ x,rfl⟩
  let G : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfBound ⟨g,hg⟩ (2*K) (fun x y ↦ by
    change |g x-g y| ≤ 2*K
    rw [sub_eq_add_neg]
    refine (abs_add_le (g x) (-g y)).trans ?_
    rw [abs_neg]
    linarith [hB x,hB y])
  have hG := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ G
  change Tendsto (fun n ↦ ∫ x, g x ∂(μ n : Measure X)) atTop
    (𝓝 (∫ x, g x ∂(ν : Measure X))) at hG
  have hD : Tendsto (fun n ↦ (∫ x, f n x ∂(μ n : Measure X)) -
      (∫ x, g x ∂(μ n : Measure X))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hf,hU (ε/2) (by positivity)] with n hfn hUn
    rw [Real.dist_eq,sub_zero,← integral_sub
      (hfn.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace (f n)))
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))]
    have h := norm_integral_le_of_norm_le_const (μ := (μ n : Measure X))
      (Eventually.of_forall (fun x ↦ (by simpa [Real.norm_eq_abs] using (hUn x).le :
        ‖f n x-g x‖ ≤ ε/2)))
    exact (by simpa [Real.norm_eq_abs] using h : |∫ x, (f n x-g x) ∂(μ n : Measure X)| ≤ ε/2) |>.trans_lt (by linarith)
  simpa only [sub_add_cancel,zero_add] using hD.add hG

theorem finiteBayesValue_movingCompactPrior_tendsto {A : ℝ}
    {μ : ℕ → ProbabilityMeasure (StrengthInterval A)}
    {ν : ProbabilityMeasure (StrengthInterval A)} (hμ : Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun T ↦ finiteBayesValue T (scaledFinitePrior T (μ T))) atTop
      (𝓝 (gaussianBayesValue (scaledGaussianPrior ν))) := by
  letI : CompactSpace (StrengthInterval A) := isCompact_iff_compactSpace.mp isCompact_Icc
  let f (T : ℕ) (a : StrengthInterval A) :=
    finiteRisk T (localAccuracy T a) (finiteBayes (scaledFinitePrior T (μ T)))
  let g (a : StrengthInterval A) := gaussianRisk a (gaussianBayes (scaledGaussianPrior ν))
  have hAcc (T : ℕ) : Measurable (fun a : StrengthInterval A ↦ localAccuracy T a) :=
    measurable_subtype_coe.div_const _
  have hF (T : ℕ) : finiteBayesValue T (scaledFinitePrior T (μ T)) =
      ∫ a, f T a ∂(μ T : Measure (StrengthInterval A)) := by
    rw [finiteBayesValue,scaledFinitePrior,integral_map (hAcc T).aemeasurable
      (measurable_finiteRisk_strength T _).aestronglyMeasurable]
    rfl
  have hG : gaussianBayesValue (scaledGaussianPrior ν) =
      ∫ a, g a ∂(ν : Measure (StrengthInterval A)) := by
    change (∫ a : ℝ, gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) ∂
      Measure.map (fun a : StrengthInterval A ↦ (a:ℝ)) (ν : Measure (StrengthInterval A))) = _
    exact integral_map measurable_subtype_coe.aemeasurable
      (measurable_gaussianRisk_compact_bayes ν).aestronglyMeasurable
  rw [hG]
  simp_rw [hF]
  refine compact_integral_moving hμ ?_ ?_ ?_
  · exact (continuousOn_gaussianRisk_of_compact_prior ν).comp_continuous continuous_subtype_val
      (fun a ↦ a.2.1)
  · filter_upwards [eventually_gt_atTop (0:ℕ),compactPrior_eventually_small (A := A)] with T hT hsmall
    exact (continuousOn_finiteRisk T _).comp_continuous
      (continuous_subtype_val.div_const _) (fun a ↦
        ⟨div_nonneg a.2.1 (Real.sqrt_nonneg _),(abs_lt.mp (compactPrior_localAccuracy_small hsmall a)).2.le⟩)
  · intro ε hε
    exact (eventually_finiteRisk_uniform_on_compact hμ isCompact_Icc (fun _ ha ↦ ha.1) hε).mono
      (fun T hT a ↦ hT a a.2)

/-- This also applies along any strictly increasing subsequence of horizons
by extending the compact priors on missing dates with their limit. -/
theorem gaussianBayesValue_eq_of_subseq_finiteOptimal {A V : ℝ}
    {i : ℕ → ℕ} (hi : StrictMono i)
    {μ : ℕ → ProbabilityMeasure (StrengthInterval A)}
    {ν : ProbabilityMeasure (StrengthInterval A)} (hμ : Tendsto μ atTop (𝓝 ν))
    (hopt : ∀ᶠ n in atTop, isFiniteOptimalPrior (i n) (scaledFinitePrior (i n) (μ n)))
    (hV : Tendsto finiteValue atTop (𝓝 V)) :
    gaussianBayesValue (scaledGaussianPrior ν) = V := by
  obtain ⟨m,hm,he,_⟩ := exists_tendsto_extension hi hμ
  have h := (finiteBayesValue_movingCompactPrior_tendsto hm).comp hi.tendsto_atTop
  apply tendsto_nhds_unique h
  refine (hV.comp hi.tendsto_atTop).congr' ?_
  filter_upwards [hopt] with n hn
  change finiteValue (i n) = finiteBayesValue (i n) (scaledFinitePrior (i n) (m (i n)))
  rw [he n]
  exact hn.2.symm

#print axioms finiteBayesValue_movingCompactPrior_tendsto
#print axioms gaussianBayesValue_eq_of_subseq_finiteOptimal
end
end MathProofs.SequentialRobustLearning
