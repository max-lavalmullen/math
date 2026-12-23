import MathProofs.WassersteinExpandingCutoff
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Quantified removal of the target cutoff, including the derivative
term in the entropy-flux integration by parts. -/
open ContinuousLinearMap MeasureTheory Filter Set
open scoped ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

def entropyTargetCutoff (n : ℕ) := expandingTargetCutoff E ((n:ℝ)+1)

theorem entropyTargetCutoff_eventually_eq (y : E) :
    ∀ᶠ n in atTop, entropyTargetCutoff n =ᶠ[𝓝 y] fun _ ↦ 1 := by
  have L : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
  filter_upwards [L.eventually (eventually_gt_atTop (‖y‖))] with n hn
  exact expandingTargetCutoff_eventually_one E hn

theorem integral_entropyTargetCutoff {f : E → ℝ} (hf : Integrable f μ) :
    Tendsto (fun n ↦ ∫ y, entropyTargetCutoff n y * f y ∂μ) atTop (𝓝 (∫ y, f y ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun y ↦ ‖f y‖)
    (fun n ↦ ((expandingTargetCutoff_smooth E ((n:ℝ)+1)).continuous.aestronglyMeasurable).mul hf.aestronglyMeasurable) hf.norm
  · intro n
    exact Eventually.of_forall fun y ↦ by
      change |entropyTargetCutoff n y*f y| ≤ |f y|
      rw [entropyTargetCutoff,abs_mul,abs_of_nonneg (expandingTargetCutoff_atLeastZero E _ _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (expandingTargetCutoff_atMostOne E _ _)
  · exact Eventually.of_forall fun (y : E) ↦ (tendsto_const_nhds (x:=f y)).congr'
      ((entropyTargetCutoff_eventually_eq y).mono fun n hn ↦ by
        change f y = entropyTargetCutoff n y * f y
        rw [show entropyTargetCutoff n y = 1 from hn.eq_of_nhds,one_mul])

theorem integral_entropyTargetCutoff_derivative {f : E → ℝ} (hf : Integrable f μ) (e : E) :
    Tendsto (fun n ↦ ∫ y, (fderiv ℝ (entropyTargetCutoff n) y e) * f y ∂μ) atTop (𝓝 0) := by
  obtain ⟨C,hC,U⟩ := expandingTargetCutoff_gradient_bound E
  have hd (n : ℕ) : Continuous (fun y : E ↦ fderiv ℝ (entropyTargetCutoff n) y e) :=
    (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
      ((expandingTargetCutoff_smooth E ((n:ℝ)+1)).continuous_fderiv (by simp))
  have hb (n : ℕ) (y : E) : ‖fderiv ℝ (entropyTargetCutoff n) y e‖ ≤ C*‖e‖ := by
    have hr : 0 < (n:ℝ)+1 := by positivity
    have H := U ((n:ℝ)+1) hr y
    refine ((fderiv ℝ (entropyTargetCutoff n) y).le_opNorm e).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact H.trans (div_le_self hC (by linarith [show 0 ≤ (n:ℝ) by positivity]))
  have T : Tendsto (fun n ↦ ∫ y, (fderiv ℝ (entropyTargetCutoff n) y e) * f y ∂μ)
      atTop (𝓝 (∫ _ : E, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun y ↦ (C*‖e‖)*‖f y‖)
      (fun n ↦ (hd n).aestronglyMeasurable.mul hf.aestronglyMeasurable) (hf.norm.const_mul _)
    · intro n
      exact Eventually.of_forall fun y ↦ by
        change ‖(fderiv ℝ (entropyTargetCutoff n) y e) * f y‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hb n y) (norm_nonneg _)
    · exact Eventually.of_forall fun y ↦ tendsto_const_nhds.congr'
        ((entropyTargetCutoff_eventually_eq y).mono fun n hn ↦ by
          change (0:ℝ) = (fderiv ℝ (entropyTargetCutoff n) y e) * f y
          rw [hn.fderiv_eq]
          simp)
  rwa [integral_zero] at T

theorem entropy_target_distribution_remove_cutoff (e : E) {F G H : E → ℝ}
    (iF : Integrable F μ) (iG : Integrable G μ) (iH : Integrable H μ)
    (hh : ∀ n : ℕ, (∫ y, entropyTargetCutoff n y * F y ∂μ) =
      (∫ y, entropyTargetCutoff n y * G y ∂μ) +
        ∫ y, (fderiv ℝ (entropyTargetCutoff n) y e) * H y ∂μ) :
    (∫ y, F y ∂μ) = ∫ y, G y ∂μ := by
  have L := integral_entropyTargetCutoff iF
  have R := (integral_entropyTargetCutoff iG).add (integral_entropyTargetCutoff_derivative iH e)
  rw [add_zero] at R
  exact tendsto_nhds_unique L (R.congr fun n ↦ (hh n).symm)

#print axioms entropy_target_distribution_remove_cutoff
end
end WassersteinHarmonicMapUniqueness
