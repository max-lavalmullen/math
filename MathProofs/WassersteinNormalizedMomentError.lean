import MathProofs.WassersteinSpatialRegularizerMass
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Unit-mass averaging preserves the local error with coefficient one.
The translated time bump has mass exactly one at each interior point. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem normalized_weight_moment_error {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    {w f : Z → ℝ} (iw : Integrable w μ) (p : ∀ z, 0 ≤ w z)
    (nw : (∫ z, w z ∂μ) = 1) (ifw : Integrable (fun z ↦ w z*f z) μ)
    {m E : ℝ} (bound : ∀ᵐ z ∂μ, w z ≠ 0 → |f z-m| ≤ E) :
    |(∫ z, w z*f z ∂μ)-m| ≤ E := by
  have ie : Integrable (fun z ↦ w z*(f z-m)) μ := by
    simpa only [mul_sub,mul_comm _ m] using ifw.sub (iw.const_mul m)
  have eq : (∫ z, w z*(f z-m) ∂μ) = (∫ z, w z*f z ∂μ)-m := by
    simp_rw [mul_sub]
    rw [integral_sub ifw (iw.mul_const m),integral_mul_const,nw,one_mul]
  rw [← eq]
  apply (abs_integral_le_integral_abs).trans
  calc
    _ ≤ ∫ z, E*w z ∂μ := by
      apply integral_mono_ae ie.abs (iw.const_mul _)
      filter_upwards [bound] with z hz
      by_cases h : w z = 0
      · simp [h]
      · rw [abs_mul,abs_of_nonneg (p _),mul_comm (E)]
        exact mul_le_mul_of_nonneg_left (hz h) (p z)
    _ = E := by rw [integral_const_mul,nw,mul_one]

theorem shifted_time_regularizer_real_mass {s t ε : ℝ} {η : ℝ → ℝ}
    (iη : Integrable η volume) (pη : ∀ u, 0 ≤ η u)
    (nη : (∫ u, η u ∂volume) = 1)
    (hη : ∀ u ∉ Icc (-ε) ε, η u = 0) (ht0 : ε < t) (hts : t+ε ≤ s) :
    (∫ u in Ioc 0 s, η (t-u) ∂volume) = 1 := by
  have nη' : (∫⁻ u, ENNReal.ofReal (η u) ∂volume) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal iη (ae_of_all _ pη),nη,ENNReal.ofReal_one]
  have F : AEStronglyMeasurable (fun u ↦ η (t-u)) ((volume : Measure ℝ).restrict (Ioc 0 s)) :=
    (iη.comp_sub_left t).aestronglyMeasurable.restrict
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun u ↦ pη (t-u))) F]
  rw [show (∫⁻ u in Ioc 0 s, ENNReal.ofReal (η (t-u)) ∂volume) = 1 from
    shifted_time_regularizer_mass _ nη' (fun u hu ↦ by simp [hη u hu]) ht0 hts,ENNReal.toReal_one]

theorem interior_weighted_time_test_error {s t ε : ℝ} {η G : ℝ → ℝ}
    (iη : Integrable η volume) (pη : ∀ u, 0 ≤ η u)
    (nη : (∫ u, η u ∂volume) = 1)
    (hη : ∀ u ∉ Icc (-ε) ε, η u = 0) (ht0 : ε < t) (hts : t+ε ≤ s)
    (mG : AEStronglyMeasurable G ((volume : Measure ℝ).restrict (Ioc 0 s)))
    (bG : ∃ C, ∀ u, ‖G u‖ ≤ C) {m E : ℝ}
    (hG : ∀ᵐ u ∂((volume : Measure ℝ).restrict (Ioc 0 s)),
      t-u ∈ Icc (-ε) ε → |G u-m| ≤ E) :
    |(∫ u in Ioc 0 s, η (t-u)*G u ∂volume)-m| ≤ E := by
  have iw := (iη.comp_sub_left t).restrict (s:=Ioc 0 s)
  have iGw : Integrable (fun u ↦ η (t-u)*G u)
      ((volume : Measure ℝ).restrict (Ioc 0 s)) := by
    simpa only [mul_comm] using iw.bdd_mul mG bG
  apply normalized_weight_moment_error _ iw (fun _ ↦ pη _)
    (shifted_time_regularizer_real_mass iη pη nη hη ht0 hts) iGw
  filter_upwards [hG] with u hu hne
  exact hu (by by_contra h; exact hne (hη _ h))

#print axioms normalized_weight_moment_error
#print axioms shifted_time_regularizer_real_mass
#print axioms interior_weighted_time_test_error
end
end WassersteinHarmonicMapUniqueness
