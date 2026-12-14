import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.L2Space

/-! Finite mass controls the squared first moment, including the zero mass case. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
theorem convexOn_real_sq_univ : ConvexOn ℝ (univ : Set ℝ) (fun r : ℝ ↦ r^2) := by
  refine ⟨convex_univ, ?_⟩
  intro r _ s _ a b ha hb hab
  simp only [smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (r-s)),
    congrArg (fun c : ℝ ↦ c*(a*r^2+b*s^2)) hab]

theorem norm_integral_sq_le_action {Z H' : Type*} [MeasurableSpace Z] [NormedAddCommGroup H']
    [NormedSpace ℝ H'] {μ : Measure Z} [IsProbabilityMeasure μ] {f : Z → H'} (hf : MemLp f 2 μ) :
    ‖∫ x, f x ∂μ‖^2 ≤ ∫ x, ‖f x‖^2 ∂μ := by
  have B : (∫ x, ‖f x‖ ∂μ)^2 ≤ ∫ x, ‖f x‖^2 ∂μ :=
    convexOn_real_sq_univ.map_integral_le (by fun_prop) isClosed_univ
      (ae_of_all _ (fun _ ↦ mem_univ _)) (hf.norm.integrable (by norm_num))
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) 2).trans B

theorem norm_integral_sq_le_finite_mass_action {Z H' : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup H'] [NormedSpace ℝ H'] {μ : Measure Z} [IsFiniteMeasure μ]
    {f : Z → H'} (hf : MemLp f 2 μ) :
    ‖∫ x, f x ∂μ‖^2 ≤ μ.real univ * ∫ x, ‖f x‖^2 ∂μ := by
  by_cases h : μ univ = 0
  · simp [measure_univ_eq_zero.mp h]
  let c := μ univ
  have htop : c ≠ ⊤ := measure_ne_top _ _
  let ν := c⁻¹ • μ
  letI : IsProbabilityMeasure ν := ⟨by
    rw [show ν = _ from rfl,Measure.smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_cancel h htop⟩
  have hn : MemLp f 2 ν := hf.smul_measure (ENNReal.inv_ne_top.mpr h)
  have H0 := norm_integral_sq_le_action hn
  have P : 0 < c.toReal := ENNReal.toReal_pos h htop
  simp only [ν,integral_smul_measure,ENNReal.toReal_inv,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr P.le),smul_eq_mul] at H0
  have J := mul_le_mul_of_nonneg_right H0 (sq_nonneg c.toReal)
  have e₁ : (c.toReal⁻¹ * ‖∫ x, f x ∂μ‖)^2 * c.toReal^2 = ‖∫ x, f x ∂μ‖^2 := by
    field_simp [P.ne'] <;> ring
  have e₂ : (c.toReal⁻¹ * ∫ x, ‖f x‖^2 ∂μ) * c.toReal^2 =
      c.toReal * ∫ x, ‖f x‖^2 ∂μ := by
    field_simp [P.ne'] <;> ring
  rw [e₁,e₂] at J
  exact J

theorem smoothed_momentum_action_bound {Z H' : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup H'] [NormedSpace ℝ H'] {μ : Measure Z} [IsFiniteMeasure μ]
    {f : Z → H'} (hf : MemLp f 2 μ) {r : ℝ} (hr : μ.real univ ≤ r) :
    ‖∫ x, f x ∂μ‖^2 / r ≤ ∫ x, ‖f x‖^2 ∂μ := by
  have n : 0 ≤ ∫ x, ‖f x‖^2 ∂μ := integral_nonneg (fun _ ↦ sq_nonneg _)
  have r0 := ENNReal.toReal_nonneg.trans hr
  rcases r0.eq_or_lt with rfl|rp
  · simpa using n
  exact (div_le_iff₀ rp).mpr ((norm_integral_sq_le_finite_mass_action hf).trans
    ((mul_le_mul_of_nonneg_right hr n).trans_eq (mul_comm _ _)))

#print axioms convexOn_real_sq_univ
#print axioms norm_integral_sq_le_action
#print axioms norm_integral_sq_le_finite_mass_action
#print axioms smoothed_momentum_action_bound
end
end WassersteinHarmonicMapUniqueness
