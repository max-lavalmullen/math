import Mathlib.MeasureTheory.Function.L2Space

/-! Comparison of an L² square against a bounded measurable weight. -/
open MeasureTheory Filter InnerProductSpace
open scoped InnerProductSpace ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {Z F : Type*} [MeasurableSpace Z] {μ : Measure Z}
variable [NormedAddCommGroup F]

theorem weighted_sq_integrable_bound {u : Z → F} (hu : MemLp u 2 μ)
    {w : Z → ℝ} (hw : AEStronglyMeasurable w μ) {B : ℝ} (B0 : 0 ≤ B)
    (b : ∀ᵐ x ∂μ, ‖w x‖ ≤ B) :
    Integrable (fun x => (w x)^2*‖u x‖^2) μ ∧
    (∫ x, (w x)^2*‖u x‖^2 ∂μ) ≤ B^2*(∫ x, ‖u x‖^2 ∂μ) := by
  have a : Integrable (fun x => ‖u x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have j := a.const_mul (B^2)
  have h : ∀ᵐ x ∂μ, (w x)^2*‖u x‖^2 ≤ B^2*‖u x‖^2 := by
    filter_upwards [b] with x hx
    have q := pow_le_pow_left₀ (norm_nonneg (w x)) hx 2
    rw [Real.norm_eq_abs,sq_abs] at q
    exact mul_le_mul_of_nonneg_right q (sq_nonneg _)
  have i : Integrable (fun x => (w x)^2*‖u x‖^2) μ := by
    apply j.mono' (by simpa only [pow_two] using (hw.mul hw).mul (hu.aestronglyMeasurable.norm.mul hu.aestronglyMeasurable.norm))
    filter_upwards [h] with x hx
    change ‖(w x)^2*‖u x‖^2‖ ≤ _
    rwa [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact ⟨i,(integral_mono_ae i j h).trans_eq (integral_const_mul (B^2) _)⟩

theorem vector_norm_sq_eq_integral [InnerProductSpace ℝ F] {u : Z → F}
    (hu : MemLp u 2 μ) :
    ‖hu.toLp u‖^2 = ∫ x, ‖u x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

#print axioms weighted_sq_integrable_bound
#print axioms vector_norm_sq_eq_integral
end
end WassersteinHarmonicMapUniqueness
