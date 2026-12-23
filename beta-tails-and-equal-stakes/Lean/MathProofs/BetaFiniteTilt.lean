import MathProofs.BetaExponentialTilt
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The same tilt comparison for unnormalized right/left branch measures. -/
namespace BetaTails
open MeasureTheory Set

noncomputable section

theorem finite_positive_level_tilt (ν : FiniteMeasure ℝ) (hne : ν ≠ 0)
    {f : ℝ → ℝ} (hf : Integrable f (ν : Measure ℝ)) {t : ℝ} (ht : 0 < t)
    (hae : ∀ᵐ s ∂(ν : Measure ℝ), s ∈ Ici (0 : ℝ))
    (hmono : MonotoneOn f (Ici 0))
    {A B : Set ℝ} (hA : 0 < (ν : Measure ℝ) A) (hB : 0 < (ν : Measure ℝ) B)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, x < y ∧ f x < f y) :
    (∫ s, f s * Real.exp (-t*s) ∂(ν : Measure ℝ)) /
        (∫ s, Real.exp (-t*s) ∂(ν : Measure ℝ)) <
      (∫ s, f s ∂(ν : Measure ℝ)) / (ν.mass : ℝ) := by
  let μ : Measure ℝ := ν.normalize
  haveI : IsProbabilityMeasure μ := ν.normalize.property
  have hs : μ = ν.mass⁻¹ • (ν : Measure ℝ) := ν.toMeasure_normalize_eq_of_nonzero hne
  have hm : 0 < ν.mass := pos_iff_ne_zero.mpr (ν.mass_nonzero_iff.mpr hne)
  have hmR : 0 < (ν.mass : ℝ) := by exact_mod_cast hm
  have hf' : Integrable f μ := by rw [hs]; exact hf.smul_measure_nnreal
  have hAE : ∀ᵐ s ∂μ, s ∈ Ici (0 : ℝ) := by
    rw [hs]
    exact Measure.ae_smul_measure hae _
  have hnon (S : Set ℝ) (hS : 0 < (ν : Measure ℝ) S) : 0 < μ S := by
    rw [hs, Measure.coe_nnreal_smul_apply]
    exact ENNReal.mul_pos (by exact_mod_cast (inv_ne_zero hm.ne')) hS.ne'
  have hh := positive_level_exponential_tilt μ hf' ht hAE hmono (hnon A hA) (hnon B hB) hsep
  have hI (g : ℝ → ℝ) : (∫ s, g s ∂μ) = (ν.mass : ℝ)⁻¹ * ∫ s, g s ∂(ν : Measure ℝ) := by
    rw [hs,integral_smul_nnreal_measure]
    rfl
  rw [hI,hI,hI, mul_div_mul_left _ _ (inv_ne_zero hmR.ne')] at hh
  simpa only [div_eq_mul_inv,mul_comm] using hh

#print axioms finite_positive_level_tilt
end
end BetaTails
