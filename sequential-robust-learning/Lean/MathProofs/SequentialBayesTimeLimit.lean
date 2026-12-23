import MathProofs.SequentialCompactRiskLimit
import MathProofs.SequentialTimeMesh
import MathProofs.SequentialCountMass

/-! The manuscript's Gaussian time integral is the limit of the actual finite
Bayes-rule date averages, when the priors are confined to a common compact set. -/
open scoped BigOperators Topology
open Filter Set MeasureTheory ProbabilityTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem compactPrior_eventually_small {A : ℝ} :
    ∀ᶠ T : ℕ in atTop, |A * localAccuracy T 1| < 1 := by
  have H := (localAccuracy_tendsto_zero (a := fun _ ↦ (1:ℝ)) tendsto_const_nhds).const_mul A
  have H' : Tendsto (fun T ↦ |A*localAccuracy T 1|) atTop (𝓝 0) := by simpa using H.abs
  exact H'.eventually (p := fun x ↦ x < 1) (gt_mem_nhds zero_lt_one)

theorem compactPrior_localAccuracy_small {A : ℝ} {T : ℕ} (h : |A*localAccuracy T 1| < 1)
    (a : StrengthInterval A) : |localAccuracy T a| < 1 := by
  have hb : |(a:ℝ)| ≤ |A| := by rw [abs_of_nonneg a.2.1]; exact a.2.2.trans (le_abs_self A)
  have h' : localAccuracy T a = (a:ℝ)*localAccuracy T 1 := by simp [localAccuracy,div_eq_mul_inv]
  rw [h',abs_mul]
  rw [abs_mul] at h
  exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans_lt h

/-- Single-date limit for actual Bayes rules under bounded weakly converging priors. -/
theorem terminalCountRisk_compactPrior_limit {A : ℝ} {μ : ℕ → ProbabilityMeasure (StrengthInterval A)}
    {ν : ProbabilityMeasure (StrengthInterval A)} (hμ : Tendsto μ atTop (𝓝 ν))
    {t : ℕ → ℕ} (ht : Tendsto t atTop atTop)
    {a : ℕ → ℝ} {a₀ s : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    (hs : Tendsto (fun T ↦ timeRatio T (t T)) atTop (𝓝 s)) :
    Tendsto (fun T ↦ terminalCountRisk (t T) (localAccuracy T (a T)) (finiteBayes (scaledFinitePrior T (μ T)) (t T)))
      atTop (𝓝 (gaussianDateRisk a₀ s (gaussianBayes (scaledGaussianPrior ν) s))) := by
  have H := referenceRisk_integral_limit hμ ht hs (localAccuracy_tendsto_zero (a := fun _ ↦ (1:ℝ)) tendsto_const_nhds)
    (localLogBaseline_tendsto ha hs) (localLogTilt_tendsto ha hs)
  rw [referenceLoss_integral_eq_gaussianDateRisk] at H
  have hD : (fun z : ℝ ↦ compactKernelPosterior ν s z 0) = gaussianBayes (scaledGaussianPrior ν) s := by
    funext z
    exact (compactKernelPosterior_eq_gaussian ν s z).symm
  rw [hD] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_gt_atTop (0:ℕ)),
    compactPrior_eventually_small (A := A),Metric.tendsto_nhds.mp (localAccuracy_tendsto_zero ha) 1 zero_lt_one]
    with T hT hdt hSmall hI
  rw [Real.dist_eq,sub_zero] at hI
  rw [fairLaw_integral_real,terminalCountRisk]
  apply Finset.sum_congr rfl
  intro k hk
  have hK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [scaledFinitePrior,compactKernelPosterior_eq_finite (μ T) hT.ne' hdt hK
    (compactPrior_localAccuracy_small hSmall),
    local_countProbability_marginal hdt hK hI,local_countOracle_tanh hdt hK hI]
  simp [safeCompactReport,hSmall,referenceLoss,normalizedOracle,localMarginalRatio,localOracle,mul_assoc]

private theorem terminalCountRisk_local_bound {T t : ℕ} {a : ℝ} (ht : 0 < t)
    (hx : localAccuracy T a ∈ Set.Icc 0 1) (hX : |localAccuracy T a| < 1)
    {d : ℕ → ℝ} (hd : ∀ k ≤ t, |d k| ≤ 1/2) :
    |terminalCountRisk t (localAccuracy T a) d| ≤ 1 := by
  unfold terminalCountRisk
  rw [abs_of_nonneg (Finset.sum_nonneg (fun k _ ↦
    mul_nonneg (countProbability_nonneg hx t k) (sq_nonneg _))),← countProbability_sum_one (localAccuracy T a) t]
  apply Finset.sum_le_sum
  intro k hk
  have hK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [local_countOracle_tanh ht hK hX]
  have hB : |localOracle T t a (normalizedCount t k)| ≤ 1/2 :=
    normalizedOracle_abs_le _ _
  have H := (abs_sub (localOracle T t a (normalizedCount t k)) (d k)).trans
    (add_le_add hB (hd k hK))
  have H' : (localOracle T t a (normalizedCount t k)-d k)^2 ≤ 1 := by
    have HH := pow_le_pow_left₀ (abs_nonneg _) (show
      |localOracle T t a (normalizedCount t k)-d k| ≤ 1 from by linarith) 2
    simpa [sq_abs] using HH
  simpa using mul_le_mul_of_nonneg_left H' (countProbability_nonneg hx t k)

theorem finiteRisk_compactPrior_gaussianRisk_limit {A : ℝ} {μ : ℕ → ProbabilityMeasure (StrengthInterval A)}
    {ν : ProbabilityMeasure (StrengthInterval A)} (hμ : Tendsto μ atTop (𝓝 ν))
    {a : ℕ → ℝ} {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    (ha₀ : ∀ᶠ T : ℕ in atTop, 0 ≤ a T) :
    Tendsto (fun T ↦ finiteRisk T (localAccuracy T (a T)) (finiteBayes (scaledFinitePrior T (μ T))))
      atTop (𝓝 (gaussianRisk a₀ (gaussianBayes (scaledGaussianPrior ν)))) := by
  unfold finiteRisk gaussianRisk
  apply bounded_dateAverage_tendsto (C := 1)
  · filter_upwards [eventually_gt_atTop (0:ℕ),compactPrior_eventually_small (A := A),ha₀,
      Metric.tendsto_nhds.mp (localAccuracy_tendsto_zero ha) 1 zero_lt_one] with T hT hsmall haT hI t ht
    rw [Real.dist_eq,sub_zero] at hI
    have htp : 0 < t := (Finset.mem_Icc.mp ht).1
    have hX : localAccuracy T (a T) ∈ Set.Icc 0 1 :=
      ⟨div_nonneg haT (Real.sqrt_nonneg _),(abs_lt.mp hI).2.le⟩
    change |terminalCountRisk t (localAccuracy T (a T)) (finiteBayes (scaledFinitePrior T (μ T)) t)| ≤ 1
    apply terminalCountRisk_local_bound htp hX hI
    intro k hk
    rw [scaledFinitePrior,compactKernelPosterior_eq_finite (μ T) hT.ne' htp hk
      (compactPrior_localAccuracy_small hsmall)]
    exact compactKernelPosterior_abs_le _ _ _ _ hsmall
  · intro s _ t ht hs _
    exact terminalCountRisk_compactPrior_limit hμ ht ha hs

#print axioms terminalCountRisk_compactPrior_limit
#print axioms finiteRisk_compactPrior_gaussianRisk_limit
end
end MathProofs.SequentialRobustLearning
