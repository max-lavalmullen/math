import MathProofs.SequentialGaussianTruncation
import MathProofs.SequentialGaussianStateAppendix

/-! The state-error certificate uses the same validated half-line cutoff. -/
open scoped Topology
open Filter Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem appendix_state_tail_integral {a b w u : ℝ}
    (ha : |a| ≤ (11:ℝ)/2) (hw : w ∈ Ioo 0 1) (hu : u ∈ Icc 0 1) :
    |∫ z in Ioi (14:ℝ), appendixStateKernel a b w u z| < (2:ℝ)/10^12 := by
  refine appendix_abs_tail_of_bound ?_ ?_
  · have hp : Measurable phi := by
      have h : Continuous phi := by unfold phi; fun_prop
      exact h.measurable
    have hf : Measurable (fun z : ℝ ↦ saddleForecast b w (u^2) z) := by
      unfold saddleForecast
      fun_prop
    unfold appendixStateKernel
    fun_prop
  intro z hz
  unfold appendixStateKernel
  let E := phi (z-11/2)
  have hE : 0 ≤ E := (phi_pos _).le
  have hA : |a*u| ≤ (11:ℝ)/2 := by
    rw [abs_mul,abs_of_nonneg hu.1]
    simpa using (mul_le_mul_of_nonneg_left hu.2 (abs_nonneg a)).trans (by simpa using ha)
  have h (x : ℝ) (hx : z-11/2 ≤ x) : phi x ≤ E := by
    unfold E phi
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply Real.exp_le_exp.mpr
    have h := pow_le_pow_left₀ (show 0 ≤ z-11/2 by linarith) hx 2
    linarith only [h]
  have h₁ := h (z-a*u) (by linarith only [(abs_le.mp hA).2])
  have h₂ := h (z+a*u) (by linarith only [(abs_le.mp hA).1])
  have hd := saddleForecast_bounded b w (u^2) z hw
  have hP := square_sub_le_one_of_half hd (p := (1:ℝ)/2) (by norm_num)
  have hN := square_sub_le_one_of_half hd (p := -(1:ℝ)/2) (by norm_num)
  have hS := add_nonneg (mul_nonneg (phi_pos (z-a*u)).le (sq_nonneg (1/2-saddleForecast b w (u^2) z)))
    (mul_nonneg (phi_pos (z+a*u)).le (sq_nonneg (-(1:ℝ)/2-saddleForecast b w (u^2) z)))
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hu.1) hS)]
  have hF₁ : phi (z-a*u)*(1/2-saddleForecast b w (u^2) z)^2 ≤ E :=
    by simpa using mul_le_mul h₁ hP (sq_nonneg _) hE
  have hF₂ : phi (z+a*u)*(-(1:ℝ)/2-saddleForecast b w (u^2) z)^2 ≤ E :=
    by simpa using mul_le_mul h₂ hN (sq_nonneg _) hE
  have hquad : (4:ℝ) ≤ 40*(z+11/2)^2 := by nlinarith only [hz,sq_nonneg (z-14)]
  calc
    _ ≤ 2*(E+E) := mul_le_mul (by linarith [hu.2]) (add_le_add hF₁ hF₂)
      (add_nonneg (mul_nonneg (phi_pos _).le (sq_nonneg _)) (mul_nonneg (phi_pos _).le (sq_nonneg _)))
      (by norm_num)
    _ = 4*E := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hquad hE

#print axioms appendix_state_tail_integral
end
end MathProofs.SequentialRobustLearning
