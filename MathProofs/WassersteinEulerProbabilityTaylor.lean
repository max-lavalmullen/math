import MathProofs.WassersteinEulerTaylor
import MathProofs.WassersteinFinitePhaseDerivative

/-! Integrate the pointwise frozen-step Taylor estimate against the
initial probability without introducing a compactness factor. -/
open MeasureTheory Set Filter Function
open scoped ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem frozen_euler_probability_taylor
    (m : Measure E) [IsProbabilityMeasure m]
    {f : E → ℝ} (fs : ContDiff ℝ 1 f) (fc : HasCompactSupport f)
    {V : E → E} (cV : Continuous V) {M B h : ℝ}
    (hM : ∀ x, ‖V x‖ ≤ M) (B0 : 0 ≤ B) (hh : 0 ≤ h)
    (lip : ∀ x y, ‖fderiv ℝ f y-fderiv ℝ f x‖ ≤ B*‖y-x‖) :
    |(∫ x, f (x+h • V x) ∂m) - (∫ x, f x ∂m) -
      h*(∫ x, fderiv ℝ f x (V x) ∂m)| ≤ (B*M^2/2)*h^2 := by
  let f₁ (x : E) := f (x+h • V x)
  let q (x : E) := fderiv ℝ f x (V x)
  have c1 : Continuous f₁ := fs.continuous.comp (continuous_id.add (continuous_const.smul cV))
  have cq : Continuous q := (fs.continuous_fderiv le_rfl).clm_apply cV
  obtain ⟨A,hA⟩ := compact_fun_uniform_norm_bound fs.continuous fc
  obtain ⟨D,hD⟩ := compact_fun_uniform_norm_bound (fs.continuous_fderiv le_rfl) (fc.fderiv ℝ)
  have m0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have i1 : Integrable f₁ m := Integrable.of_bound c1.aestronglyMeasurable A
    (ae_of_all _ fun _ ↦ hA _)
  have i0 : Integrable f m := Integrable.of_bound fs.continuous.aestronglyMeasurable A (ae_of_all _ hA)
  have iq : Integrable q m := Integrable.of_bound cq.aestronglyMeasurable (D*M)
    (ae_of_all _ fun x ↦ ((fderiv ℝ f x).le_opNorm _).trans
      (mul_le_mul (hD _) (hM _) (norm_nonneg _) ((norm_nonneg _).trans (hD 0))))
  have eq : (∫ x, f₁ x ∂m) - (∫ x, f x ∂m) - h*(∫ x, q x ∂m) =
      ∫ x, (f₁ x-f x-h*q x) ∂m := by
    have isub : Integrable (fun x ↦ f₁ x-f x) m := i1.sub i0
    rw [integral_sub isub (iq.const_mul _),integral_sub i1 i0,integral_const_mul]
  have est (x : E) : ‖f₁ x-f x-h*q x‖ ≤ (B*M^2/2)*h^2 := by
    rw [Real.norm_eq_abs]
    exact (frozen_euler_taylor_remainder fs lip hh x (V x)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hM x) 2) B0) (by norm_num))
        (sq_nonneg h))
  change |(∫ x, f₁ x ∂m) - (∫ x, f x ∂m) - h*(∫ x, q x ∂m)| ≤ _
  rw [eq,← Real.norm_eq_abs]
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const (ae_of_all m est)

#print axioms frozen_euler_probability_taylor
end
end WassersteinHarmonicMapUniqueness
