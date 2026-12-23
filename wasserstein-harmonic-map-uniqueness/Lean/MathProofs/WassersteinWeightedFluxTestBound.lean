import MathProofs.WassersteinCapL2Transfer

/-! A quantitative measure-theoretic bridge from a cutoff-weighted
boundary flux square estimate to testing by functions supported in
the plateau of that cutoff. No assumptions on the flux away from the
cutoff are needed. -/
open Set Filter MeasureTheory InnerProductSpace
open scoped ENNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {Y : Type*} [MeasurableSpace Y]

theorem integral_test_mul_of_cutoff_flux_square {σ : Measure Y}
    {f k χ : Y → ℝ} (hf : MemLp f 2 σ) (mk : Measurable k)
    (mc : Measurable χ) (c0 : ∀ x, 0 ≤ χ x)
    (plateau : ∀ x, f x ≠ 0 → χ x = 1)
    (j : Integrable (fun x ↦ χ x*(k x)^2) σ)
    {B : ℝ} (B0 : 0 ≤ B) (Bbd : (∫ x, χ x*(k x)^2 ∂σ) ≤ B^2) :
    (∫ x, f x*k x ∂σ) ≤ B*Real.sqrt (∫ x, (f x)^2 ∂σ) := by
  let w (x : Y) := Real.sqrt (χ x)*k x
  have ws (x : Y) : w x ^ 2 = χ x * (k x)^2 := by
    simp only [w,mul_pow,Real.sq_sqrt (c0 x)]
  have wm : Measurable w := (Real.continuous_sqrt.measurable.comp mc).mul mk
  have hw : MemLp w 2 σ := (memLp_two_iff_integrable_sq wm.aestronglyMeasurable).mpr
    (by simpa only [ws] using j : Integrable (fun x ↦ (w x)^2) σ)
  let v₂ := hf.toLp f
  let w₂ := hw.toLp w
  have B₂ : ‖w₂‖ ≤ B := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) B0
    change ‖hw.toLp w‖^2 ≤ _
    rw [real_L2_norm_sq_eq_integral_memLp hw]
    simpa only [ws] using Bbd
  have vb : Real.sqrt (∫ x, (f x)^2 ∂σ) = ‖v₂‖ := by
    rw [← real_L2_norm_sq_eq_integral_memLp hf,Real.sqrt_sq (norm_nonneg _)]
  have z : inner ℝ v₂ w₂ = ∫ x, f x*k x ∂σ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hw.coeFn_toLp] with x a b
    change v₂ x = f x at a
    change w₂ x = w x at b
    change inner ℝ (v₂ x) (w₂ x) = _
    rw [a,b]
    by_cases hx : f x = 0
    · simp [hx]
    · simp [w,plateau x hx,RCLike.inner_apply,mul_comm]
  rw [← z,vb,mul_comm B]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left B₂ (norm_nonneg _))

#print axioms integral_test_mul_of_cutoff_flux_square
end
end WassersteinHarmonicMapUniqueness
