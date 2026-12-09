import MathProofs.BetaDensityMeasure

/-! Finite-measure comparison of a decreasing marker under an increasing likelihood tilt. -/
namespace BetaTails
open Set MeasureTheory
noncomputable section

theorem finite_level_likelihood_decrease (ν : FiniteMeasure ℝ) (hne : ν ≠ 0)
    {f g : ℝ → ℝ} (hf : Integrable f (ν : Measure ℝ)) (hg : Integrable g (ν : Measure ℝ))
    (hfg : Integrable (fun s => f s*g s) (ν : Measure ℝ))
    (hden : 0 < ∫ s, f s ∂(ν : Measure ℝ))
    (hae : ∀ᵐ s ∂(ν : Measure ℝ), s ∈ Ici (0 : ℝ))
    (hfmono : MonotoneOn f (Ici 0)) (hganti : AntitoneOn g (Ici 0))
    {A B : Set ℝ} (hA : 0 < (ν : Measure ℝ) A) (hB : 0 < (ν : Measure ℝ) B)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, f x < f y ∧ g y < g x) :
    (∫ s, f s*g s ∂(ν : Measure ℝ)) / (∫ s, f s ∂(ν : Measure ℝ)) <
      (∫ s, g s ∂(ν : Measure ℝ)) / (ν.mass : ℝ) := by
  let μ : Measure ℝ := ν.normalize
  haveI : IsProbabilityMeasure μ := ν.normalize.property
  have hs : μ = ν.mass⁻¹ • (ν : Measure ℝ) := ν.toMeasure_normalize_eq_of_nonzero hne
  have hm : 0 < ν.mass := pos_iff_ne_zero.mpr (ν.mass_nonzero_iff.mpr hne)
  have hmR : 0 < (ν.mass : ℝ) := by exact_mod_cast hm
  have hI (h : ℝ → ℝ) : (∫ s, h s ∂μ) = (ν.mass : ℝ)⁻¹ * ∫ s, h s ∂(ν : Measure ℝ) := by
    rw [hs,integral_smul_nnreal_measure]
    rfl
  have hf' : Integrable f μ := by rw [hs]; exact hf.smul_measure_nnreal
  have hg' : Integrable g μ := by rw [hs]; exact hg.smul_measure_nnreal
  have hfg' : Integrable (fun s => f s*g s) μ := by rw [hs]; exact hfg.smul_measure_nnreal
  have hAE : ∀ᵐ s ∂μ, s ∈ Ici (0 : ℝ) := by
    rw [hs]
    exact Measure.ae_smul_measure hae _
  have hnon (S : Set ℝ) (hS : 0 < (ν : Measure ℝ) S) : 0 < μ S := by
    rw [hs,Measure.coe_nnreal_smul_apply]
    exact ENNReal.mul_pos (by exact_mod_cast (inv_ne_zero hm.ne')) hS.ne'
  have H := opposite_covariance_lt μ hf' hg' hfg' measurableSet_Ici hAE
    (fun _ hx _ hy => oppositeDifference_nonnegative_of_orders hfmono hganti hx hy)
    (hnon A hA) (hnon B hB)
    (fun x hx y hy => mul_pos_of_neg_of_neg (sub_neg.mpr (hsep x hx y hy).1)
      (sub_neg.mpr (hsep x hx y hy).2))
  rw [hI,hI,hI] at H
  rw [div_lt_div_iff₀ hden hmR]
  have H' := mul_lt_mul_of_pos_left H (mul_pos hmR hmR)
  field_simp [hmR.ne'] at H'
  have hc : (ν.mass : ℝ) * (ν.mass : ℝ) * (∫ s, f s*g s ∂(ν : Measure ℝ)) / (ν.mass : ℝ) =
      (∫ s, f s*g s ∂(ν : Measure ℝ)) * (ν.mass : ℝ) := by field_simp [hmR.ne']; ring
  rw [hc] at H'
  simpa only [mul_comm (∫ s, f s ∂(ν : Measure ℝ))] using H'

#print axioms finite_level_likelihood_decrease
end
end BetaTails
