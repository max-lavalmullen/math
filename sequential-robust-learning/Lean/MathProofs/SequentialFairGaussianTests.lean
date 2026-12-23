import MathProofs.SequentialFairCharacteristic
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Distribution.FourierSchwartz

/-! Convergence of the actual fair-count laws against Schwartz/Fourier
tests, proved from Fourier inversion and dominated convergence. -/
open scoped BigOperators ENNReal NNReal Topology FourierTransform
open MeasureTheory ProbabilityTheory Set Finset Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section

def fairLaw (t : ℕ) : Measure ℝ :=
  ∑ k ∈ range (t+1), ENNReal.ofReal (fairCount t k) • Measure.dirac (normalizedCount t k)

theorem fairCount_sum_one (t : ℕ) : (∑ k ∈ range (t+1), fairCount t k) = 1 := by
  simpa using fairCount_exp_affine t 0

instance fairLaw_probability (t : ℕ) : IsProbabilityMeasure (fairLaw t) := by
  constructor
  rw [fairLaw,Measure.finset_sum_apply _ _ Set.univ]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ fairCount_nonneg t k),fairCount_sum_one,ENNReal.ofReal_one]

theorem fairLaw_integral_complex (t : ℕ) (f : ℝ → ℂ) :
    (∫ x, f x ∂fairLaw t) = ∑ k ∈ range (t+1), (fairCount t k : ℂ) * f (normalizedCount t k) := by
  unfold fairLaw
  rw [integral_finset_sum_measure (fun k _ ↦ (integrable_dirac (by simp)).smul_measure
    ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (fairCount_nonneg t _),
    Complex.real_smul]

theorem charFun_fairLaw (t : ℕ) (r : ℝ) : charFun (fairLaw t) r = fairCharacteristic t r := by
  rw [charFun_apply_real,fairLaw_integral_complex,fairCharacteristic]
  push_cast
  rfl

theorem fairLaw_charFun_tendsto (r : ℝ) :
    Tendsto (fun t : ℕ ↦ charFun (fairLaw t) r) atTop (𝓝 (charFun (gaussianReal 0 1) r)) := by
  simpa only [charFun_fairLaw] using fairCharacteristic_tendsto_gaussian r

private theorem integrate_fourierInv_eq_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {g : ℝ → ℂ} (hg : Integrable g volume) :
    (∫ x, (𝓕⁻ g) x ∂μ) = ∫ r, charFun μ (2*Real.pi*r) * g r := by
  let F (p : ℝ × ℝ) : ℂ := Complex.exp (((2*Real.pi*p.2*p.1 : ℝ) : ℂ)*Complex.I) * g p.2
  have he (x : ℝ) : (𝓕⁻ g) x = ∫ r, F (x,r) := by
    rw [Real.fourierIntegralInv_eq']
    apply integral_congr_ae
    exact Eventually.of_forall fun r ↦ by simp [F,RCLike.inner_apply,smul_eq_mul,mul_assoc,mul_comm,mul_left_comm]
  have hnorm (p : ℝ × ℝ) : ‖F p‖ = ‖g p.2‖ := by
    simp [F,norm_mul,Complex.norm_exp]
  let P := measurePreserving_snd (μ := μ) (ν := (volume : Measure ℝ))
  have hg₂ : Integrable (fun p : ℝ × ℝ ↦ ‖g p.2‖) (μ.prod volume) :=
    (P.integrable_comp hg.norm.aestronglyMeasurable).2 hg.norm
  have hg₃ : Integrable (fun p : ℝ × ℝ ↦ g p.2) (μ.prod volume) :=
    (P.integrable_comp hg.aestronglyMeasurable).2 hg
  have hE : Continuous (fun p : ℝ × ℝ ↦ Complex.exp (((2*Real.pi*p.2*p.1 : ℝ) : ℂ)*Complex.I)) := by
    fun_prop
  have hm : AEStronglyMeasurable F (μ.prod volume) :=
    hE.aestronglyMeasurable.mul hg₃.aestronglyMeasurable
  have hi : Integrable F (μ.prod volume) :=
    hg₂.mono' hm (Eventually.of_forall fun p ↦ le_of_eq (hnorm p))
  simp_rw [he]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun r ↦ by
    change (∫ x, F (x,r) ∂μ) = charFun μ (2*Real.pi*r) * g r
    rw [charFun_apply_real]
    simp only [F,Complex.ofReal_mul,integral_mul_const]

theorem fairLaw_integral_fourier_test {f : ℝ → ℂ} (hfc : Continuous f)
    (hf : Integrable f volume) (hF : Integrable (𝓕 f) volume) :
    Tendsto (fun t : ℕ ↦ ∫ x, f x ∂fairLaw t) atTop
      (𝓝 (∫ x, f x ∂gaussianReal 0 1)) := by
  let g := 𝓕 f
  have H (μ : Measure ℝ) [IsProbabilityMeasure μ] :
      (∫ x, f x ∂μ) = ∫ r, charFun μ (2*Real.pi*r) * g r := by
    rw [← integrate_fourierInv_eq_charFun μ hF,hfc.fourier_inversion hf hF]
  simp_rw [H]
  apply tendsto_integral_of_dominated_convergence (bound := fun r ↦ ‖g r‖)
  · intro t
    exact ((measurable_charFun (μ := fairLaw t)).comp
      (measurable_const.mul measurable_id)).aestronglyMeasurable.mul
      hF.aestronglyMeasurable
  · exact hF.norm
  · intro t
    exact Eventually.of_forall fun r ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_charFun_le_one _)
  · exact Eventually.of_forall fun r ↦ (fairLaw_charFun_tendsto (2*Real.pi*r)).mul tendsto_const_nhds

theorem fairLaw_integral_schwartz (f : SchwartzMap ℝ ℂ) :
    Tendsto (fun t : ℕ ↦ ∫ x, f x ∂fairLaw t) atTop
      (𝓝 (∫ x, f x ∂gaussianReal 0 1)) := by
  apply fairLaw_integral_fourier_test f.continuous f.integrable
  exact (SchwartzMap.fourierTransformCLM ℂ f).integrable

#print axioms fairLaw_probability
#print axioms fairLaw_charFun_tendsto
#print axioms fairLaw_integral_schwartz
end
end MathProofs.SequentialRobustLearning
