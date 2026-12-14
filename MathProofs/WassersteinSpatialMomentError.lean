import MathProofs.WassersteinNormalizedMomentError
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Integral.Prod

/-! Shrinking normalized spatial bumps approximate a compact continuous
test uniformly in its center. -/
open MeasureTheory Set Filter Function
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  (μ : Measure Y) [SFinite μ]

def spatialSmoothedTest (χ f : Y → ℝ) (y : Y) : ℝ :=
  ∫ w, χ w * f (y+w) ∂μ

theorem spatial_smoothed_test_measurable {χ f : Y → ℝ} (hχ : Measurable χ)
    (hf : Measurable f) : Measurable (spatialSmoothedTest μ χ f) := by
  have m : Measurable (fun z : Y×Y ↦ χ z.2 * f (z.1+z.2)) :=
    (hχ.comp measurable_snd).mul (hf.comp (measurable_fst.add measurable_snd))
  exact m.stronglyMeasurable.integral_prod_right'.measurable

theorem spatial_smoothed_test_bound {χ f : Y → ℝ} (iχ : Integrable χ μ)
    (pχ : ∀ w, 0 ≤ χ w) (nχ : ∫ w, χ w ∂μ = 1)
    {B : ℝ} (hB : ∀ y, ‖f y‖ ≤ B) (y : Y) :
    ‖spatialSmoothedTest μ χ f y‖ ≤ B := by
  unfold spatialSmoothedTest
  calc
    _ ≤ ∫ w, B*χ w ∂μ := by
      apply norm_integral_le_of_norm_le (iχ.const_mul B)
      exact ae_of_all _ fun w ↦ by
        rw [norm_mul,Real.norm_of_nonneg (pχ w),mul_comm B]
        exact mul_le_mul_of_nonneg_left (hB _) (pχ w)
    _ = B := by rw [integral_const_mul,nχ,mul_one]

theorem spatial_smoothed_test_uniform_error {f : Y → ℝ}
    (fc : Continuous f) (fk : HasCompactSupport f)
    {E : ℝ} (e0 : 0 < E) :
    ∃ r : ℝ, 0 < r ∧ ∀ (χ : Y → ℝ), Integrable χ μ →
      (∀ w, 0 ≤ χ w) → (∫ w, χ w ∂μ) = 1 →
      tsupport χ ⊆ Metric.ball 0 r →
      ∀ y, |spatialSmoothedTest μ χ f y - f y| ≤ E := by
  have hf := fk.uniformContinuous_of_continuous fc
  obtain ⟨r,r0,hr⟩ := Metric.uniformContinuous_iff.mp hf E e0
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp (fk.isCompact_range fc).isBounded
  refine ⟨r,r0,?_⟩
  intro χ iχ pχ nχ sχ y
  have mf : Continuous (fun w ↦ f (y+w)) := fc.comp (continuous_const.add continuous_id)
  have i : Integrable (fun w ↦ χ w*f (y+w)) μ := by
    simpa only [mul_comm] using iχ.bdd_mul mf.aestronglyMeasurable
      ⟨B,fun w ↦ hB _ (mem_range_self _)⟩
  apply normalized_weight_moment_error μ iχ pχ nχ i
  refine ae_of_all _ fun w hw ↦ ?_
  have hh : ‖w‖ < r := by
    simpa only [Metric.mem_ball,dist_zero_right] using sχ (subset_closure hw)
  apply le_of_lt
  rw [← Real.dist_eq]
  exact hr (by simpa [dist_eq_norm] using hh)

#print axioms spatial_smoothed_test_measurable
#print axioms spatial_smoothed_test_bound
#print axioms spatial_smoothed_test_uniform_error
end
end WassersteinHarmonicMapUniqueness
