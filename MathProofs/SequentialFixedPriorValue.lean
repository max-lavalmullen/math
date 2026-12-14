import MathProofs.SequentialBayesTimeLimit
import MathProofs.SequentialFiniteTimeTail
import Mathlib.MeasureTheory.Integral.Prod
import MathProofs.SequentialFiniteMinimax

/-! Evaluate a fixed compact scaled prior in the two exact Bayesian models and
take the limit through the observation, time and prior integrals. -/
open scoped BigOperators Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem gaussianBayes_compact_joint_continuous {A : ℝ}
    (ν : ProbabilityMeasure (StrengthInterval A)) :
    Continuous (fun p : ℝ × ℝ ↦ gaussianBayes (scaledGaussianPrior ν) p.1 p.2) := by
  have hE (p : ℝ × ℝ) : gaussianBayes (scaledGaussianPrior ν) p.1 p.2 =
      compactKernelPosterior ν p.1 p.2 0 := compactKernelPosterior_eq_gaussian ν p.1 p.2
  simp_rw [hE]
  apply continuous_iff_seqContinuous.mpr
  intro p p₀ hp
  have h₁ : Tendsto (fun n ↦ (p n).1) atTop (𝓝 p₀.1) := (continuous_fst.tendsto p₀).comp hp
  have h₂ : Tendsto (fun n ↦ (p n).2) atTop (𝓝 p₀.2) := (continuous_snd.tendsto p₀).comp hp
  exact compactKernelPosterior_param_limit tendsto_const_nhds h₁ h₂ tendsto_const_nhds

theorem measurable_gaussianRisk_compact_bayes {A : ℝ} (ν : ProbabilityMeasure (StrengthInterval A)) :
    Measurable (fun a ↦ gaussianRisk a (gaussianBayes (scaledGaussianPrior ν))) := by
  let f : (ℝ × ℝ) × ℝ → ℝ := fun p ↦
    gaussianMarginal p.1.1 p.1.2 p.2 *
      (gaussianOracle p.1.1 p.1.2 p.2-gaussianBayes (scaledGaussianPrior ν) p.1.2 p.2)^2
  have hB := gaussianBayes_compact_joint_continuous ν
  have hO := continuous_tanh_real
  have hc : Continuous f := by unfold f gaussianMarginal gaussianOracle phi; fun_prop
  have hi : StronglyMeasurable (fun p : ℝ × ℝ ↦ ∫ z, f (p,z)) := hc.stronglyMeasurable.integral_prod_right'
  have hJ : StronglyMeasurable (fun a : ℝ ↦ ∫ s, (∫ z, f ((a,s),z)) ∂volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    hi.integral_prod_right'
  unfold gaussianRisk
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact hJ.measurable

theorem measurable_finiteRisk_strength (T : ℕ) (d : ℕ → ℕ → ℝ) :
    Measurable (fun x ↦ finiteRisk T x d) := by
  have hP (t k : ℕ) := (continuous_countProbability t k).measurable
  have hO (t k : ℕ) : Measurable (fun x ↦ countOracle x t k) := by
    simp_rw [countOracle_eq_ratio]
    exact (continuous_countFirst t k).measurable.div (hP t k)
  unfold finiteRisk
  exact (Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun k _ ↦
    (hP t k).mul (((hO t k).sub measurable_const).pow_const 2)).div_const _

theorem scaledFixedPrior_terminalBound {A : ℝ} (ν : ProbabilityMeasure (StrengthInterval A)) :
    ∀ᶠ T : ℕ in atTop, ∀ a : StrengthInterval A,
    |finiteRisk T (localAccuracy T a) (finiteBayes (scaledFinitePrior T ν))| ≤ 1 := by
  filter_upwards [eventually_gt_atTop (0:ℕ),compactPrior_eventually_small (A := A)] with T hT hA a
  have hX : localAccuracy T a ∈ Set.Icc 0 1 :=
    ⟨div_nonneg a.2.1 (Real.sqrt_nonneg _),(abs_lt.mp (compactPrior_localAccuracy_small hA a)).2.le⟩
  let r (t : ℕ) := terminalCountRisk t (localAccuracy T a) (finiteBayes (scaledFinitePrior T ν) t)
  have hR : ∀ t ∈ Finset.Icc 1 T, r t ∈ Set.Icc 0 1 := by
    intro t ht
    apply terminalCountRisk_bounded hX t
    intro k hk
    rw [scaledFinitePrior,compactKernelPosterior_eq_finite ν hT.ne' (Finset.mem_Icc.mp ht).1 hk
      (compactPrior_localAccuracy_small hA)]
    have H := abs_le.mp (compactKernelPosterior_abs_le ν (timeRatio T t) (normalizedCount t k) (localAccuracy T 1) hA)
    exact ⟨by linarith [H.1],H.2⟩
  change |(∑ t ∈ Finset.Icc 1 T, r t)/(T:ℝ)| ≤ 1
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  rw [abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun t ht ↦ (hR t ht).1) hT'.le),div_le_one hT']
  calc
    _ ≤ ∑ t ∈ Finset.Icc 1 T, (1:ℝ) := Finset.sum_le_sum fun t ht ↦ (hR t ht).2
    _ = _ := by simp [Nat.card_Icc]

theorem finiteBayesValue_fixedCompactPrior_tendsto {A : ℝ} (ν : ProbabilityMeasure (StrengthInterval A)) :
    Tendsto (fun T ↦ finiteBayesValue T (scaledFinitePrior T ν)) atTop
      (𝓝 (gaussianBayesValue (scaledGaussianPrior ν))) := by
  let U := (ν : Measure (StrengthInterval A))
  let r (T : ℕ) (a : StrengthInterval A) :=
    finiteRisk T (localAccuracy T a) (finiteBayes (scaledFinitePrior T ν))
  let g (a : StrengthInterval A) := gaussianRisk a (gaussianBayes (scaledGaussianPrior ν))
  have hAcc (T : ℕ) : Measurable (fun a : StrengthInterval A ↦ localAccuracy T a) :=
    measurable_subtype_coe.div_const _
  have hR (T : ℕ) : finiteBayesValue T (scaledFinitePrior T ν) = ∫ a, r T a ∂U := by
    rw [finiteBayesValue,scaledFinitePrior,integral_map (hAcc T).aemeasurable
      (measurable_finiteRisk_strength T _).aestronglyMeasurable]
    rfl
  have hG : gaussianBayesValue (scaledGaussianPrior ν) = ∫ a, g a ∂U := by
    change (∫ a : ℝ, gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) ∂
      Measure.map (fun a : StrengthInterval A ↦ (a:ℝ)) U) = _
    exact integral_map measurable_subtype_coe.aemeasurable
      (measurable_gaussianRisk_compact_bayes ν).aestronglyMeasurable
  rw [hG]
  simp_rw [hR]
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ (1:ℝ))
  · exact Eventually.of_forall fun T ↦ ((measurable_finiteRisk_strength T _).comp (hAcc T)).aestronglyMeasurable
  · exact (scaledFixedPrior_terminalBound ν).mono fun T hT ↦
      Eventually.of_forall fun a ↦ by simpa [Real.norm_eq_abs] using hT a
  · exact integrable_const _
  · exact Eventually.of_forall fun a ↦ finiteRisk_compactPrior_gaussianRisk_limit
      tendsto_const_nhds tendsto_const_nhds (Eventually.of_forall fun _ ↦ a.2.1)

theorem fixedCompactPrior_value_eventually_below_minimax {A : ℝ}
    (ν : ProbabilityMeasure (StrengthInterval A)) {v : ℝ}
    (hv : v < gaussianBayesValue (scaledGaussianPrior ν)) :
    ∀ᶠ T : ℕ in atTop, v < finiteValue T := by
  have h := (finiteBayesValue_fixedCompactPrior_tendsto ν).eventually
    (p := fun r ↦ v < r) (lt_mem_nhds hv)
  filter_upwards [h,eventually_gt_atTop (0:ℕ),compactPrior_eventually_small (A := A)] with T hT hpos hsmall
  obtain ⟨μ,d,hμ,hd,hV,hW,hU,_⟩ := finite_minimax_attained_unique T hpos
  have hMap : Measurable (fun a : StrengthInterval A ↦ localAccuracy T a) :=
    measurable_subtype_coe.div_const _
  have hPrior : FinitePrior (scaledFinitePrior T ν) := by
    refine ⟨isProbabilityMeasure_map hMap.aemeasurable,?_⟩
    rw [scaledFinitePrior,Measure.map_apply hMap isClosed_Icc.measurableSet.compl]
    have hE : (fun a : StrengthInterval A ↦ localAccuracy T a) ⁻¹' (Set.Icc (0:ℝ) 1)ᶜ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro a hA
      exact hA (show localAccuracy T a ∈ Set.Icc (0:ℝ) 1 from
        ⟨div_nonneg a.2.1 (Real.sqrt_nonneg _),(abs_lt.mp (compactPrior_localAccuracy_small hsmall a)).2.le⟩)
    rw [hE,measure_empty]
  exact hT.trans_le (hU _ hPrior)

#print axioms fixedCompactPrior_value_eventually_below_minimax
#print axioms finiteBayesValue_fixedCompactPrior_tendsto
end
end MathProofs.SequentialRobustLearning
