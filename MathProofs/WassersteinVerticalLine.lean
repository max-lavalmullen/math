import MathProofs.WassersteinVerticalFTC

/-! Trace and strip estimates for a single scalar vertical slice. -/
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem vertical_trace_bound {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) {T : ℝ} (hT : 0 < T) :
    (u 0)^2 ≤ (2/T) * (∫ t in 0..T, (u t)^2) + 2*T * (∫ t in 0..T, (deriv u t)^2) := by
  let A := ∫ t in 0..T, (deriv u t)^2
  let B := ∫ t in 0..T, (u t)^2
  have A₀ : 0 ≤ A := intervalIntegral.integral_nonneg (μ := volume) hT.le (fun _ _ ↦ sq_nonneg _)
  have iB := (hu.continuous.pow 2).intervalIntegrable (μ := volume) 0 T
  have bound : ∀ s ∈ Icc (0:ℝ) T, (u 0)^2 ≤ 2*(u s)^2 + 2*T*A := fun s hs ↦
    (vertical_value_sq_le hu hs.1 hs.2).trans (add_le_add_left (by
      exact mul_le_mul_of_nonneg_right (by linarith [hs.2]) A₀) _)
  have I := intervalIntegral.integral_mono_on hT.le
    (continuous_const.intervalIntegrable (μ := volume) 0 T)
    ((iB.const_mul 2).add (continuous_const.intervalIntegrable (μ := volume) 0 T)) bound
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (iB.const_mul 2)
    (continuous_const.intervalIntegrable (μ := volume) 0 T), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at I
  simp only [sub_zero,smul_eq_mul] at I
  change T * (u 0)^2 ≤ 2*B + T*(2*T*A) at I
  have L : (u 0)^2 ≤ (2*B + T*(2*T*A))/T := (le_div_iff₀ hT).2 (by simpa only [mul_comm] using I)
  convert L using 1
  field_simp
  ring

theorem vertical_strip_zero_bound {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (h0 : u 0 = 0)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in 0..T, (u t)^2) ≤ T^2 * (∫ t in 0..T, (deriv u t)^2) := by
  let A := ∫ t in 0..T, (deriv u t)^2
  have A₀ : 0 ≤ A := intervalIntegral.integral_nonneg (μ := volume) hT (fun _ _ ↦ sq_nonneg _)
  have I (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) : (u s)^2 ≤ T*A := by
    have V := vertical_endpoint_l2 hu hs.1
    rw [h0,sub_zero,sub_zero] at V
    have J : (∫ t in 0..s, (deriv u t)^2) ≤ A := by
      unfold A
      rw [intervalIntegral.integral_of_le hs.1,intervalIntegral.integral_of_le hT]
      refine setIntegral_mono_set ((hu.continuous_deriv le_rfl).pow 2).integrableOn_Ioc
        (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      exact Eventually.of_forall fun _ hx ↦ ⟨hx.1,hx.2.trans hs.2⟩
    exact V.trans ((mul_le_mul_of_nonneg_left J hs.1).trans (mul_le_mul_of_nonneg_right hs.2 A₀))
  have J := intervalIntegral.integral_mono_on hT
    ((hu.continuous.pow 2).intervalIntegrable (μ := volume) 0 T)
    (continuous_const.intervalIntegrable (μ := volume) 0 T) I
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at J
  simpa only [A,pow_two,mul_assoc] using J

#print axioms vertical_trace_bound
#print axioms vertical_strip_zero_bound
end
end WassersteinHarmonicMapUniqueness
