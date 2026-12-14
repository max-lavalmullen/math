import MathProofs.WassersteinLabelCovariance

/-! The exact weighted duality estimate used with the actual label
commutator and the actual label dissipation. -/
open MeasureTheory Set Filter
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem label_pairing_cauchy_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ρ c h : X → ℝ} (mρ : Measurable ρ) (mc : Measurable c) (mh : Measurable h)
    (ρpos : ∀ x, 0 < ρ x)
    (ic : Integrable (fun x ↦ (c x)^2/ρ x) μ)
    (ih : Integrable (fun x ↦ ρ x*(h x)^2) μ) :
    (∫ x,h x*c x ∂μ)^2 ≤ (∫ x,ρ x*(h x)^2 ∂μ)*(∫ x,(c x)^2/ρ x ∂μ) := by
  let f (x : X) := Real.sqrt (ρ x)*h x
  let g (x : X) := c x/Real.sqrt (ρ x)
  have f₂ (x : X) : (f x)^2 = ρ x*(h x)^2 := by
    dsimp only [f]
    rw [mul_pow,Real.sq_sqrt (ρpos x).le]
  have g₂ (x : X) : (g x)^2 = (c x)^2/ρ x := by
    dsimp only [g]
    rw [div_pow,Real.sq_sqrt (ρpos x).le]
  have fg (x : X) : f x*g x = h x*c x := by
    dsimp only [f,g]
    field_simp [(Real.sqrt_pos.mpr (ρpos x)).ne'] <;> ring
  have F : MemLp f 2 μ := (memLp_two_iff_integrable_sq
    (mρ.sqrt.mul mh).aestronglyMeasurable).mpr
    (ih.congr (Eventually.of_forall fun x ↦ (f₂ x).symm))
  have G : MemLp g 2 μ := (memLp_two_iff_integrable_sq
    (mc.div mρ.sqrt).aestronglyMeasurable).mpr
    (ic.congr (Eventually.of_forall fun x ↦ (g₂ x).symm))
  have H := integral_cauchy_schwarz_sq_real F G
  simpa only [fg,f₂,g₂] using H

theorem label_pairing_from_defect {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ρ c h : X → ℝ} (mρ : Measurable ρ) (mc : Measurable c) (mh : Measurable h)
    (ρpos : ∀ x, 0 < ρ x)
    (ic : Integrable (fun x ↦ (c x)^2/ρ x) μ)
    (ih : Integrable (fun x ↦ ρ x*(h x)^2) μ)
    {K : ℝ} (B : (∫ x,(c x)^2/ρ x ∂μ) ≤ K/4) :
    (2*(∫ x,h x*c x ∂μ))^2 ≤ (∫ x,ρ x*(h x)^2 ∂μ)*K := by
  have C := label_pairing_cauchy_sq mρ mc mh ρpos ic ih
  have hp : 0 ≤ ∫ x,ρ x*(h x)^2 ∂μ := integral_nonneg fun x ↦ mul_nonneg (ρpos x).le (sq_nonneg _)
  have U := C.trans (mul_le_mul_of_nonneg_left B hp)
  linarith only [mul_le_mul_of_nonneg_left U (by norm_num : (0:ℝ) ≤ 4)]

#print axioms label_pairing_from_defect
end
end WassersteinHarmonicMapUniqueness
