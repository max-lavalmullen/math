import MathProofs.SequentialGaussianHalfLine
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Exact time substitution s=u² after reflecting the observation integral.
The resulting nonnegative-domain formulas are those used in Appendix (10). -/
open scoped Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1000000

theorem continuous_saddleLossKernel (i : Fin 3) (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    Continuous (saddleLossKernel i a b w) := by
  have hT : Continuous Real.tanh := by
    rw [show Real.tanh = (fun z : ℝ ↦ Real.sinh z / Real.cosh z) from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun z ↦ (Real.cosh_pos z).ne')
  have hS := continuous_saddleForecast b w hw
  have hP : Continuous phi := by
    unfold phi
    exact Continuous.div_const (by fun_prop) _
  unfold saddleLossKernel
  split_ifs <;> simp only [lossJet₀, lossJet₁, lossJet₂, observationJet₀, observationJet₁, observationJet₂,
    shiftedPhi, shiftedPhi₁, shiftedPhi₂, oracleJet₀, oracleJet₁, oracleJet₂] <;>
      fun_prop (disch := first | positivity | intro p; positivity)

private theorem continuousOn_halfLine_integral {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hF : Continuous F) (hG : Integrable G) (hBound : ∀ s ∈ Icc (0:ℝ) 1, ∀ z, ‖F (s,z)‖ ≤ G z) :
    ContinuousOn (fun s ↦ ∫ z in Ioi (0:ℝ), F (s,z)) (Icc 0 1) := by
  intro s hs
  apply tendsto_integral_filter_of_dominated_convergence (bound := G)
  · exact Eventually.of_forall fun t ↦ by
      have h : Continuous (fun z : ℝ ↦ F (t,z)) := hF.comp (continuous_const.prodMk continuous_id)
      exact h.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact Eventually.of_forall fun z ↦ hBound t ht z
  · exact hG.restrict
  · exact Eventually.of_forall fun z ↦ by
      have h : Continuous (fun t : ℝ ↦ F (t,z)) := hF.comp (continuous_id.prodMk continuous_const)
      exact h.continuousWithinAt

private theorem sq_image_window_subset :
    (fun u : ℝ ↦ u^2) '' uIcc (0:ℝ) 1 ⊆ Icc (0:ℝ) 1 := by
  rintro _ ⟨u,hu,rfl⟩
  rw [uIcc_of_le zero_le_one] at hu
  exact ⟨sq_nonneg _,by simpa using pow_le_pow_left₀ hu.1 hu.2 2⟩

theorem integral_window_sqrt_substitution {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0:ℝ) 1)) :
    (∫ s in (0:ℝ)..1, g s) = ∫ u in (0:ℝ)..1, (2*u)*g (u^2) := by
  have H := intervalIntegral.integral_comp_mul_deriv'
    (a := (0:ℝ)) (b := 1) (f := fun u : ℝ ↦ u^2) (f' := fun u ↦ 2*u)
    (fun x _ ↦ by simpa using hasDerivAt_pow 2 x) (by fun_prop : ContinuousOn (fun u : ℝ ↦ 2*u) _)
    (hg.mono sq_image_window_subset)
  simpa [Function.comp_def,mul_comm] using H.symm

def positiveLossJet (i : Fin 3) (a b w u z : ℝ) :=
  let d := saddleForecast b w (u^2) z
  if i = 0 then lossJet₀ u a z d else if i = 1 then lossJet₁ u a z d else lossJet₂ u a z d

theorem integratedSaddleJet_appendix (i : Fin 3) (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    integratedSaddleJet i a b w =
      ∫ u in (0:ℝ)..1, (∫ z in Ioi (0:ℝ), 2*u*positiveLossJet i a b w u z) := by
  rw [integratedSaddleJet_halfLine _ _ _ _ hw]
  let F := fun p : ℝ × ℝ ↦ 2*saddleLossKernel i a b w p
  have hc : Continuous F := continuous_const.mul (continuous_saddleLossKernel i a b w hw)
  have hB (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (z : ℝ) :
      ‖F (s,z)‖ ≤ 2*gaussianJetEnvelope |a| z := by
    change ‖2*saddleLossKernel i a b w (s,z)‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    exact mul_le_mul_of_nonneg_left (saddleLossKernel_norm_le i hw hs le_rfl) (by norm_num)
  have h := continuousOn_halfLine_integral hc ((gaussianJetEnvelope_integrable (abs_nonneg a)).const_mul 2) hB
  rw [integral_window_sqrt_substitution h]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  change (2*u)*(∫ z in Ioi (0:ℝ), F (u^2,z)) = (∫ z in Ioi (0:ℝ), 2*u*positiveLossJet i a b w u z)
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    simp only [F,saddleLossKernel,positiveLossJet,Prod.fst,Prod.snd,Real.sqrt_sq hu.1]
    split_ifs <;> ring

#print axioms integral_window_sqrt_substitution
#print axioms integratedSaddleJet_appendix
end
end MathProofs.SequentialRobustLearning
