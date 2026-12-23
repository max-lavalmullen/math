import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Strong convergence of bounded, pointwise-convergent scalar multipliers
on a fixed square-integrable Hilbert-valued field. -/
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : Measure X}

theorem w_l2_norm_sq {g : X → H} (hg : MemLp g 2 μ) :
    ‖hg.toLp g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

theorem w_l2_smul_mem {c : X → ℝ} {g : X → H} {C : ℝ}
    (mc : AEStronglyMeasurable c μ) (mg : MemLp g 2 μ)
    (bound : ∀ᵐ x ∂μ, ‖c x‖ ≤ C) :
    MemLp (fun x ↦ c x • g x) 2 μ := by
  apply mg.of_le_mul (mc.smul mg.1)
  filter_upwards [bound] with x hx
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem w_l2_smul_norm_bound {c : X → ℝ} {g : X → H} {C : ℝ}
    (hC : 0 ≤ C) (mc : AEStronglyMeasurable c μ) (mg : MemLp g 2 μ)
    (bound : ∀ᵐ x ∂μ, ‖c x‖ ≤ C) :
    ‖(w_l2_smul_mem mc mg bound).toLp (fun x ↦ c x • g x)‖ ≤ C * ‖mg.toLp g‖ := by
  have p : (∫ x, ‖c x • g x‖ ^ 2 ∂μ) ≤ C^2 * (∫ x, ‖g x‖ ^ 2 ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae ((w_l2_smul_mem mc mg bound).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))
      ((mg.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul _)
    filter_upwards [bound] with x hx
    rw [norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx _) (sq_nonneg _)
  rw [← w_l2_norm_sq (w_l2_smul_mem mc mg bound), ← w_l2_norm_sq mg, ← mul_pow] at p
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (mul_nonneg hC (norm_nonneg _)) p

theorem w_l2_smul_tendsto_zero {c : ℕ → X → ℝ} {g : X → H} {C : ℝ}
    (mc : ∀ n, AEStronglyMeasurable (c n) μ) (mg : MemLp g 2 μ)
    (bound : ∀ n, ∀ᵐ x ∂μ, ‖c n x‖ ≤ C)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ c n x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (w_l2_smul_mem (mc n) mg (bound n)).toLp (fun x ↦ c n x • g x))
      atTop (𝓝 0) := by
  let z (n : ℕ) := (w_l2_smul_mem (mc n) mg (bound n)).toLp (fun x ↦ c n x • g x)
  have hs : Tendsto (fun n ↦ ‖z n‖ ^ 2) atTop (𝓝 0) := by
    simp only [z, w_l2_norm_sq]
    conv_rhs => rw [← integral_zero X ℝ (μ := μ)]
    apply tendsto_integral_of_dominated_convergence (fun x ↦ C^2 * ‖g x‖^2)
    · intro n
      exact ((mc n).smul mg.1).norm.pow 2
    · exact (mg.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul _
    · intro n
      filter_upwards [bound n] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx _) (sq_nonneg _)
    · filter_upwards [lim] with x hx
      simpa using ((hx.smul (tendsto_const_nhds (x := g x))).norm).pow 2
  have hl := (Real.continuous_sqrt.tendsto (0:ℝ)).comp hs
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using hl

#print axioms w_l2_smul_norm_bound
#print axioms w_l2_smul_tendsto_zero
end
end WassersteinHarmonicMapUniqueness
