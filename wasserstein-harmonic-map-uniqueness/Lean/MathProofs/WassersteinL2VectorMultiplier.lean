import MathProofs.WassersteinL2Multiplier

/-! Bounded vector fields tending pointwise to zero can multiply a
fixed scalar L² state, with convergence in vector L². -/
open MeasureTheory Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : Measure X}

theorem w_l2_vector_multiplier_mem {c : X → H} {g : X → ℝ} {C : ℝ}
    (mc : AEStronglyMeasurable c μ) (mg : MemLp g 2 μ)
    (bound : ∀ᵐ x ∂μ, ‖c x‖ ≤ C) :
    MemLp (fun x ↦ g x • c x) 2 μ := by
  apply mg.of_le_mul (mg.1.smul mc)
  filter_upwards [bound] with x hx
  rw [norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem w_l2_vector_multiplier_tendsto_zero {c : ℕ → X → H} {g : X → ℝ} {C : ℝ}
    (mc : ∀ n, AEStronglyMeasurable (c n) μ) (mg : MemLp g 2 μ)
    (bound : ∀ n, ∀ᵐ x ∂μ, ‖c n x‖ ≤ C)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ c n x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (w_l2_vector_multiplier_mem (mc n) mg (bound n)).toLp (fun x ↦ g x • c n x))
      atTop (𝓝 0) := by
  let z (n : ℕ) := (w_l2_vector_multiplier_mem (mc n) mg (bound n)).toLp (fun x ↦ g x • c n x)
  have hs : Tendsto (fun n ↦ ‖z n‖ ^ 2) atTop (𝓝 0) := by
    simp only [z, w_l2_norm_sq]
    conv_rhs => rw [← integral_zero X ℝ (μ := μ)]
    apply tendsto_integral_of_dominated_convergence (fun x ↦ C^2 * ‖g x‖^2)
    · intro n
      exact (mg.1.smul (mc n)).norm.pow 2
    · exact (mg.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul _
    · intro n
      filter_upwards [bound n] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx _) (sq_nonneg _)
    · filter_upwards [lim] with x hx
      simpa using (((tendsto_const_nhds (x := g x)).smul hx).norm).pow 2
  have hl := (Real.continuous_sqrt.tendsto (0:ℝ)).comp hs
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using hl

theorem w_l2_multiplier_tendsto_one {c : ℕ → X → ℝ} {g : X → H}
    (mc : ∀ n, AEStronglyMeasurable (c n) μ) (mg : MemLp g 2 μ)
    (bound : ∀ n, ∀ᵐ x ∂μ, 0 ≤ c n x ∧ c n x ≤ 1)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ c n x) atTop (𝓝 1)) :
    let m (n : ℕ) := w_l2_smul_mem (mc n) mg ((bound n).mono fun _ h ↦ by
      rw [Real.norm_of_nonneg h.1]; exact h.2)
    Tendsto (fun n ↦ (m n).toLp (fun x ↦ c n x • g x)) atTop (𝓝 (mg.toLp g)) := by
  let P (n : ℕ) := w_l2_smul_mem (mc n) mg ((bound n).mono fun _ h ↦ by
    rw [Real.norm_of_nonneg h.1]; exact h.2)
  let d (n : ℕ) (x : X) := c n x-1
  have md (n : ℕ) : AEStronglyMeasurable (d n) μ := (mc n).sub aestronglyMeasurable_const
  have B (n : ℕ) : ∀ᵐ x ∂μ, ‖d n x‖ ≤ 1 := (bound n).mono (fun x h ↦ by
    rw [Real.norm_eq_abs,abs_le]
    dsimp [d]
    constructor <;> linarith [h.1,h.2])
  have L : ∀ᵐ x ∂μ, Tendsto (fun n ↦ d n x) atTop (𝓝 0) := lim.mono fun x hx ↦ by
    simpa only [d,sub_self] using hx.sub (tendsto_const_nhds (x := (1:ℝ)))
  have z := w_l2_smul_tendsto_zero md mg B L
  have eq (n : ℕ) : (w_l2_smul_mem (md n) mg (B n)).toLp (fun x ↦ d n x • g x) =
      (P n).toLp (fun x ↦ c n x • g x) - mg.toLp g := by
    rw [← MemLp.toLp_sub]
    exact (w_l2_smul_mem (md n) mg (B n)).toLp_congr _
      (Eventually.of_forall fun x ↦ by simp [d,sub_smul])
  have r := z.add (tendsto_const_nhds (x := mg.toLp g))
  simpa only [eq,sub_add_cancel,zero_add,P] using r

#print axioms w_l2_vector_multiplier_mem
#print axioms w_l2_vector_multiplier_tendsto_zero
#print axioms w_l2_multiplier_tendsto_one
end
end WassersteinHarmonicMapUniqueness
