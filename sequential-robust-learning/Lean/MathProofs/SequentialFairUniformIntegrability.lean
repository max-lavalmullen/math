import MathProofs.SequentialFairGaussianTests

/-! Common quantitative exponential envelope for the actual fair count
and Gaussian reference laws. -/
open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Set Finset Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section

def FairExponentialBound (μ : Measure ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → Integrable (fun z ↦ Real.exp (r*|z|)) μ ∧
    (∫ z, Real.exp (r*|z|) ∂μ) ≤ 2*Real.exp (r^2/2)

theorem fairLaw_integrable (t : ℕ) {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    Integrable f (fairLaw t) := by
  unfold fairLaw
  apply integrable_finset_sum_measure.mpr
  exact fun _ _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem fairLaw_integral_real (t : ℕ) (f : ℝ → ℝ) :
    (∫ x, f x ∂fairLaw t) = ∑ k ∈ range (t+1), fairCount t k * f (normalizedCount t k) := by
  unfold fairLaw
  rw [integral_finset_sum_measure (fun k _ ↦ (integrable_dirac (by simp)).smul_measure
    ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (fairCount_nonneg t _),smul_eq_mul]

theorem fairLaw_exponentialBound (t : ℕ) : FairExponentialBound (fairLaw t) := by
  intro r hr
  refine ⟨fairLaw_integrable t _, ?_⟩
  rw [fairLaw_integral_real]
  exact fairCount_exp_abs_le t hr

theorem gaussianReal_exponentialBound : FairExponentialBound (gaussianReal 0 1) := by
  intro r hr
  have hP := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) r
  have hN := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-r)
  have hBound (x : ℝ) : Real.exp (r*|x|) ≤ Real.exp (r*x) + Real.exp ((-r)*x) := by
    rcases le_or_gt 0 x with hx|hx
    · rw [abs_of_nonneg hx]; exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_neg hx,mul_neg,← neg_mul]; exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hi : Integrable (fun x ↦ Real.exp (r*|x|)) (gaussianReal 0 1) := by
    apply (hP.add hN).mono' ((Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable
    exact Eventually.of_forall fun x ↦ by
      change ‖Real.exp (r*|x|)‖ ≤ Real.exp (r*x) + Real.exp ((-r)*x)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hBound x
  refine ⟨hi, ?_⟩
  have hp' : (∫ x, Real.exp (r*x) ∂gaussianReal 0 1) = Real.exp (r^2/2) := by
    change mgf id (gaussianReal 0 1) r = _
    simp [mgf_id_gaussianReal]
  have hn' : (∫ x, Real.exp ((-r)*x) ∂gaussianReal 0 1) = Real.exp (r^2/2) := by
    change mgf id (gaussianReal 0 1) (-r) = _
    simp [mgf_id_gaussianReal]
  have H := integral_mono hi (hP.add hN) hBound
  change _ ≤ ∫ x, Real.exp (r*x) + Real.exp ((-r)*x) ∂gaussianReal 0 1 at H
  rw [integral_add hP hN,hp',hn'] at H
  linarith

theorem expEnvelope_integrable {μ : Measure ℝ} (hμ : FairExponentialBound μ)
    {f : ℝ → ℝ} (hf : Measurable f) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hB : ∀ z, |f z| ≤ C * Real.exp (A*|z|)) :
    Integrable f μ := by
  apply ((hμ A hA).1.const_mul C).mono' hf.aestronglyMeasurable
  exact Eventually.of_forall fun z ↦ by simpa only [Real.norm_eq_abs] using hB z

theorem expEnvelope_tail_bound {μ : Measure ℝ} (hμ : FairExponentialBound μ)
    {f : ℝ → ℝ} (hf : Measurable f) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hB : ∀ z, |f z| ≤ C * Real.exp (A*|z|)) (R : ℝ) :
    (∫ z in {z : ℝ | R ≤ |z|}, |f z| ∂μ) ≤
      2*C * Real.exp ((A+1)^2/2-R) := by
  let S := {z : ℝ | R ≤ |z|}
  have hs : MeasurableSet S := measurableSet_le measurable_const measurable_id.abs
  rw [← integral_indicator hs]
  have hi := (expEnvelope_integrable hμ hf hA hC hB).abs.indicator hs
  have hj := (hμ (A+1) (by linarith)).1.const_mul (C*Real.exp (-R))
  have hpt (z : ℝ) : S.indicator (fun y ↦ |f y|) z ≤
      (C*Real.exp (-R)) * Real.exp ((A+1)*|z|) := by
    by_cases hz : z ∈ S
    · change R ≤ |z| at hz
      rw [indicator_of_mem (show z ∈ S from hz)]
      refine (hB z).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC
    · rw [indicator_of_notMem hz]
      positivity
  have H := integral_mono hi hj hpt
  change _ ≤ ∫ z, (C*Real.exp (-R)) * Real.exp ((A+1)*|z|) ∂μ at H
  rw [integral_const_mul] at H
  calc
    _ ≤ _ := H
    _ ≤ (C*Real.exp (-R)) * (2*Real.exp ((A+1)^2/2)) :=
      mul_le_mul_of_nonneg_left (hμ (A+1) (by linarith)).2 (by positivity)
    _ = _ := by rw [show C*Real.exp (-R)*(2*Real.exp ((A+1)^2/2)) =
        (2*C)*(Real.exp ((A+1)^2/2)*Real.exp (-R)) by ring,← Real.exp_add,sub_eq_add_neg]

theorem polynomialExp_growth_to_exp {f : ℝ → ℝ} {A C : ℝ} (hC : 0 ≤ C) (n : ℕ)
    (hB : ∀ z, |f z| ≤ C * (1+|z|)^n * Real.exp (A*|z|)) :
    ∀ z, |f z| ≤ C * Real.exp ((A+n)*|z|) := by
  intro z
  refine (hB z).trans ?_
  rw [mul_assoc, add_mul,Real.exp_add,Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ hC
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp |z|) _

#print axioms fairLaw_exponentialBound
#print axioms gaussianReal_exponentialBound
#print axioms expEnvelope_tail_bound
end
end MathProofs.SequentialRobustLearning
