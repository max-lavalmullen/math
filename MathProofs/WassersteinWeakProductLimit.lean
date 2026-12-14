import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Basic

/-! Passing bounded test multipliers through strong L¹ convergence,
used for the exact scalar weak chain rule. -/
open Filter MeasureTheory
open scoped Topology
namespace WassersteinHarmonicMapUniqueness

theorem tendsto_integral_mul_of_L1_and_bounded_ae {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {g : ℕ → E → ℝ} {g₀ : E → ℝ}
    {u : ℕ → E → ℝ} {u₀ : E → ℝ}
    (ig : ∀ n, Integrable (g n) μ) (ig₀ : Integrable g₀ μ)
    (Lt : Tendsto (fun n ↦ ∫ x, |g n x-g₀ x| ∂μ) atTop (𝓝 0))
    (mu : ∀ n, AEStronglyMeasurable (u n) μ) (mu₀ : AEStronglyMeasurable u₀ μ)
    {C : ℝ} (hC : 0 ≤ C) (bu : ∀ n, ∀ᵐ x ∂μ, |u n x| ≤ C)
    (bu₀ : ∀ᵐ x ∂μ, |u₀ x| ≤ C)
    (aeu : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (u₀ x))) :
    Tendsto (fun n ↦ ∫ x, g n x*u n x ∂μ) atTop (𝓝 (∫ x, g₀ x*u₀ x ∂μ)) := by
  have ip {f w : E → ℝ} (hf : Integrable f μ) (hm : AEStronglyMeasurable w μ)
      (hb : ∀ᵐ x ∂μ, |w x| ≤ C) : Integrable (fun x ↦ f x*w x) μ := by
    apply (hf.abs.mul_const C).mono' (hf.aestronglyMeasurable.mul hm)
    filter_upwards [hb] with x hx
    change |f x*w x| ≤ |f x| *C
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have DD : Tendsto (fun n ↦ ∫ x, g₀ x*u n x ∂μ) atTop (𝓝 (∫ x, g₀ x*u₀ x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x ↦ |g₀ x| *C)
      (fun n ↦ ig₀.aestronglyMeasurable.mul (mu n)) (ig₀.abs.mul_const C)
    · intro n
      filter_upwards [bu n] with x hx
      change |g₀ x*u n x| ≤ |g₀ x| *C
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    · filter_upwards [aeu] with x hx
      exact tendsto_const_nhds.mul hx
  let I (n : ℕ) := ∫ x, (g n x-g₀ x)*u n x ∂μ
  have Bt (n : ℕ) : |I n| ≤ (∫ x, |g n x-g₀ x| ∂μ)*C := by
    have H := norm_integral_le_of_norm_le (((ig n).sub ig₀).abs.mul_const C) (μ:=μ)
      (f := fun x ↦ (g n x-g₀ x)*u n x) (by
        filter_upwards [bu n] with x hx
        change |(g n x-g₀ x)*u n x| ≤ |g n x-g₀ x| *C
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    simpa only [Real.norm_eq_abs, I, integral_mul_const] using H
  have IT : Tendsto I atTop (𝓝 0) := by
    apply (tendsto_iff_norm_sub_tendsto_zero).mpr
    simp only [sub_zero,Real.norm_eq_abs]
    have M := Lt.mul (tendsto_const_nhds (x := C))
    rw [zero_mul] at M
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds M
      (fun n ↦ abs_nonneg _) Bt
  have L := IT.add DD
  rw [zero_add] at L
  refine L.congr (fun n ↦ ?_)
  have Eq : I n = (∫ x, g n x*u n x ∂μ) - ∫ x, g₀ x*u n x ∂μ := by
    dsimp only [I]
    simp_rw [sub_mul]
    exact integral_sub (ip (ig n) (mu n) (bu n)) (ip ig₀ (mu n) (bu n))
  change I n + (∫ x, g₀ x*u n x ∂μ) = _
  rw [Eq,sub_add_cancel]

#print axioms tendsto_integral_mul_of_L1_and_bounded_ae
end WassersteinHarmonicMapUniqueness
