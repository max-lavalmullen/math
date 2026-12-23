import MathProofs.WassersteinDirectionalL2
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! An explicit Poincaré estimate for zero-boundary trial functions:
a single translation longer than the diameter leaves their support;
the genuine spatial difference-quotient estimate controls its energy. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure E} [SigmaFinite μ] [μ.IsAddRightInvariant]

theorem scalar_poincare_long_translation
    {R T : ℝ} (hR : 0 ≤ R) (hT : 2*R < T)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hf₀ : ∀ x, R < ‖x‖ → f x = 0)
    (z : E) (hz : ‖z‖ = 1)
    (mf : MemLp f 2 μ) (mg : MemLp (fun x ↦ fderiv ℝ f x z) 2 μ) :
    ‖mf.toLp f‖ ≤ T * ‖mg.toLp _‖ := by
  have hp : 0 < T := by linarith
  have hpw : Integrable (fun x ↦ (fderiv ℝ f x z)^2) μ :=
    (memLp_two_iff_integrable_sq mg.1).1 mg
  have D := scalarDQ_integral_sq_le hf z hp.ne' hpw
  have iF : Integrable (fun x ↦ (f x)^2) μ := (memLp_two_iff_integrable_sq mf.1).1 mf
  have he (x : E) : (f x)^2 ≤ T^2 * (scalarDQ f T x z)^2 := by
    by_cases h : R < ‖x‖
    · rw [hf₀ x h, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      positivity
    · have H := norm_sub_le (x+T•z) x
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hp.le, hz, mul_one] at H
      have b : R < ‖x+T•z‖ := by linarith [le_of_not_gt h]
      rw [scalarDQ, hf₀ _ b]
      field_simp [hp.ne'] <;> ring_nf <;> positivity
  have H :
      (∫ x, (f x)^2 ∂μ) ≤ T^2 * ∫ x, (fderiv ℝ f x z)^2 ∂μ := by
    calc
      _ ≤ ∫ x, T^2 * (scalarDQ f T x z)^2 ∂μ :=
        integral_mono iF (D.1.const_mul _) he
      _ = T^2 * ∫ x, (scalarDQ f T x z)^2 ∂μ := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left D.2 (sq_nonneg _)
  rw [← realLp_sq_norm mf, ← realLp_sq_norm mg, ← mul_pow] at H
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hp.le (norm_nonneg _))).1 H

#print axioms scalar_poincare_long_translation
end
end WassersteinHarmonicMapUniqueness
