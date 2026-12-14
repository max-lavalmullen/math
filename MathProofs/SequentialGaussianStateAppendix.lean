import MathProofs.SequentialGaussianAppendixFormula

/-! Exact half-line/Jacobian formula for the fourth state-error integrand. -/
open scoped Topology
open Filter Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1000000

theorem saddleStateErrorDate_continuous (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    Continuous (saddleStateErrorDate a b w) := by
  have hC (z : ℝ) : Continuous (fun s : ℝ ↦ saddleForecast b w s (z+a*Real.sqrt s)) := by
    unfold saddleForecast
    refine Continuous.div (by fun_prop) (by fun_prop) (fun s ↦ ?_)
    have h : 0 ≤ (1-w)/w*Real.exp (b^2*s/2) :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le) (Real.exp_nonneg _)
    linarith [Real.cosh_pos (b*Real.sqrt s*(z+a*Real.sqrt s))]
  have hZ (s : ℝ) : Continuous (fun z : ℝ ↦ saddleForecast b w s (z+a*Real.sqrt s)) := by
    unfold saddleForecast
    refine Continuous.div (by fun_prop) (by fun_prop) (fun z ↦ ?_)
    have h : 0 ≤ (1-w)/w*Real.exp (b^2*s/2) :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le) (Real.exp_nonneg _)
    linarith [Real.cosh_pos (b*Real.sqrt s*(z+a*Real.sqrt s))]
  have hP : Continuous phi := by unfold phi; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_integral_filter_of_dominated_convergence (bound := phi)
  · exact Eventually.of_forall fun t ↦
      (hP.mul ((continuous_const.sub (hZ t)).pow 2)).aestronglyMeasurable
  · exact Eventually.of_forall fun t ↦ Eventually.of_forall fun z ↦ by
      change ‖phi z*(1/2-saddleForecast b w t (z+a*Real.sqrt t))^2‖ ≤ phi z
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (phi_pos _).le (sq_nonneg _))]
      have h := square_sub_le_one_of_half (saddleForecast_bounded b w t (z+a*Real.sqrt t) hw)
        (p := (1:ℝ)/2) (by norm_num)
      simpa using mul_le_mul_of_nonneg_left h (phi_pos _).le
  · exact integrable_phi
  · exact Eventually.of_forall fun z ↦
      (continuous_const.mul ((continuous_const.sub (hC z)).pow 2)).continuousAt

def appendixStateKernel (a b w u z : ℝ) : ℝ :=
  2*u*(phi (z-a*u)*(1/2-saddleForecast b w (u^2) z)^2 +
    phi (z+a*u)*(-(1:ℝ)/2-saddleForecast b w (u^2) z)^2)

theorem saddleStateError_appendix (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    saddleStateError a b w = ∫ u in (0:ℝ)..1, ∫ z in Ioi (0:ℝ), appendixStateKernel a b w u z := by
  rw [saddleStateError, integral_window_sqrt_substitution (saddleStateErrorDate_continuous a b w hw).continuousOn]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  change (2*u)*saddleStateErrorDate a b w (u^2) = _
  rw [saddleStateErrorDate_eq_joint _ _ _ _ hw]
  change (2*u)*(∫ z, jointSaddleStateErrorKernel a b w (u^2) z) = _
  rw [integral_even_eq_two_pos (jointSaddleStateErrorKernel_integrable a b w _ hw)
    (jointSaddleStateErrorKernel_even a b w _)]
  rw [←mul_assoc,←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    unfold appendixStateKernel jointSaddleStateErrorKernel
    rw [Real.sqrt_sq hu.1]
    ring

#print axioms saddleStateError_appendix
end
end MathProofs.SequentialRobustLearning
