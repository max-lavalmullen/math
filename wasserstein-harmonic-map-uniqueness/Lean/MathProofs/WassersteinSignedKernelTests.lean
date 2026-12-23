import MathProofs.WassersteinDenseFiniteMeasureTests
import MathProofs.WassersteinHarmonicKernelMean

/-! Cancellation on a dense family of continuous tests implies cancellation
of the whole signed mixture of a Markov kernel. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] [HasOuterApproxClosed X]

section Mixture
variable {A : Type*} [MeasurableSpace A]

def positiveKernelMixture (κ : Kernel A X) (μ : Measure A) (w : A → ℝ) : Measure X :=
  (κ ∘ₖ Kernel.const Unit (μ.withDensity (fun x ↦ ENNReal.ofReal (w x)))) ()

theorem positiveKernelMixture_finite (κ : Kernel A X) [IsMarkovKernel κ]
    (μ : Measure A) {w : A → ℝ} (wi : Integrable w μ) (w0 : ∀ a, 0 ≤ w a) :
    IsFiniteMeasure (positiveKernelMixture κ μ w) := by
  haveI : IsFiniteMeasure (μ.withDensity fun a ↦ ENNReal.ofReal (w a)) :=
    isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable
      wi.aestronglyMeasurable (ae_of_all μ w0)).mpr wi)
  unfold positiveKernelMixture
  infer_instance

theorem kernel_average_integrable_mul (κ : Kernel A X) [IsMarkovKernel κ] (μ : Measure A)
    {w : A → ℝ} (wi : Integrable w μ) {f : X → ℝ} (fm : Measurable f)
    {M : ℝ} (fb : ∀ z, ‖f z‖ ≤ M) :
    Integrable (fun a ↦ w a * ∫ z, f z ∂κ a) μ := by
  have sm := fm.stronglyMeasurable.integral_kernel (κ := κ)
  have H (a : A) : ‖∫ z, f z ∂κ a‖ ≤ M := by
    simpa [measureReal_def] using
      (norm_integral_le_of_norm_le_const (μ := κ a) (ae_of_all _ fb))
  simpa only [mul_comm] using wi.bdd_mul' sm.aestronglyMeasurable (ae_of_all μ H)

theorem positiveKernelMixture_integral (κ : Kernel A X) [IsMarkovKernel κ]
    (μ : Measure A) {w : A → ℝ} (wm : Measurable w) (wi : Integrable w μ)
    (w0 : ∀ a, 0 ≤ w a) {f : X → ℝ} (fm : Measurable f) {M : ℝ} (fb : ∀ z, ‖f z‖ ≤ M) :
    (∫ z, f z ∂positiveKernelMixture κ μ w) = ∫ a, w a * (∫ z, f z ∂κ a) ∂μ := by
  haveI := positiveKernelMixture_finite κ μ wi w0
  have I : Integrable f (positiveKernelMixture κ μ w) :=
    Integrable.of_bound fm.aestronglyMeasurable M (ae_of_all _ fb)
  unfold positiveKernelMixture at I ⊢
  rw [Kernel.integral_comp I, Kernel.const_apply]
  rw [integral_withDensity_eq_integral_toReal_smul wm.ennreal_ofReal
    (ae_of_all μ (fun _ ↦ ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (w0 _), smul_eq_mul]

theorem signedKernelMixture_eq_sub (κ : Kernel A X) [IsMarkovKernel κ] (μ : Measure A)
    {w : A → ℝ} (wm : Measurable w) (wi : Integrable w μ)
    {f : X → ℝ} (fm : Measurable f) {M : ℝ} (fb : ∀ z, ‖f z‖ ≤ M) :
    (∫ a, w a * (∫ z, f z ∂κ a) ∂μ) =
      (∫ z, f z ∂positiveKernelMixture κ μ (fun a ↦ max (w a) 0)) -
      (∫ z, f z ∂positiveKernelMixture κ μ (fun a ↦ max (-w a) 0)) := by
  rw [positiveKernelMixture_integral κ μ (wm.max measurable_const) wi.pos_part
      (fun _ ↦ le_max_right _ _) fm fb,
    positiveKernelMixture_integral κ μ (wm.neg.max measurable_const) wi.neg_part
      (fun _ ↦ le_max_right _ _) fm fb,
    ← integral_sub (kernel_average_integrable_mul κ μ wi.pos_part fm fb)
      (kernel_average_integrable_mul κ μ wi.neg_part fm fb)]
  apply integral_congr_ae (ae_of_all μ (fun a ↦ ?_))
  change w a * _ = max (w a) 0 * _ - max (-w a) 0 * _
  rw [← sub_mul]
  congr 1
  rcases le_total 0 (w a) with h|h
  · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]

theorem signedKernelMixture_annihilates_borel (κ : Kernel A X) [IsMarkovKernel κ] (μ : Measure A)
    {w : A → ℝ} (wm : Measurable w) (wi : Integrable w μ)
    (D : Set C(X,ℝ)) (hd : Dense D)
    (h : ∀ g ∈ D, (∫ a, w a * (∫ z, g z ∂κ a) ∂μ) = 0)
    {f : X → ℝ} (fm : Measurable f) {M : ℝ} (fb : ∀ z, ‖f z‖ ≤ M) :
    (∫ a, w a * (∫ z, f z ∂κ a) ∂μ) = 0 := by
  let μp := positiveKernelMixture κ μ (fun a ↦ max (w a) 0)
  let μn := positiveKernelMixture κ μ (fun a ↦ max (-w a) 0)
  haveI : IsFiniteMeasure μp := positiveKernelMixture_finite κ μ wi.pos_part (fun _ ↦ le_max_right _ _)
  haveI : IsFiniteMeasure μn := positiveKernelMixture_finite κ μ wi.neg_part (fun _ ↦ le_max_right _ _)
  have E : μp = μn := by
    apply finite_measure_eq_of_dense_tests μp μn D hd
    intro g hg
    apply sub_eq_zero.mp
    exact (signedKernelMixture_eq_sub κ μ wm wi g.continuous.measurable g.norm_coe_le_norm).symm.trans
      (h g hg)
  change (∫ a, w a * (∫ z, f z ∂κ a) ∂μ) = 0
  rw [signedKernelMixture_eq_sub κ μ wm wi fm fb]
  change (∫ z, f z ∂μp) - (∫ z, f z ∂μn) = 0
  rw [E,sub_self]

#print axioms positiveKernelMixture_finite
#print axioms kernel_average_integrable_mul
#print axioms positiveKernelMixture_integral
#print axioms signedKernelMixture_eq_sub
#print axioms signedKernelMixture_annihilates_borel
end Mixture
end
end WassersteinHarmonicMapUniqueness
