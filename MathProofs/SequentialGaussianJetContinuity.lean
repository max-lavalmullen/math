import MathProofs.SequentialGaussianHalfLine

/-! Joint continuity of the actual Gaussian risk and its first two strength jets. -/
open scoped Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 2000000

theorem continuousAt_saddleLossKernel_parameters (i : Fin 3) (p : ℝ × ℝ)
    (q : ℝ × ℝ × ℝ) (hw : q.2.2 ∈ Ioo 0 1) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ saddleLossKernel i q.1 q.2.1 q.2.2 p) q := by
  have hf : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ saddleForecast q.2.1 q.2.2 p.1 p.2) q := by
    unfold saddleForecast
    apply ContinuousAt.div
    · fun_prop
    · fun_prop (disch := exact hw.1.ne')
    · have h := mul_nonneg (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le)
          (Real.exp_nonneg (q.2.1^2*p.1/2))
      exact (show 0 < 2*(Real.cosh (q.2.1*Real.sqrt p.1*p.2) +
        (1-q.2.2)/q.2.2*Real.exp (q.2.1^2*p.1/2)) from
        mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (Real.cosh_pos _) h)).ne'
  have hT : Continuous Real.tanh := by
    rw [show Real.tanh = (fun z : ℝ ↦ Real.sinh z / Real.cosh z) from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun z ↦ (Real.cosh_pos z).ne')
  have hc : Continuous phi := by unfold phi; fun_prop
  have hf' : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ saddleForecast q.2.1 q.2.2 p.1 p.2) q := hf
  unfold saddleLossKernel
  split_ifs <;> simp only [lossJet₀,lossJet₁,lossJet₂,observationJet₀,observationJet₁,observationJet₂,
    shiftedPhi,shiftedPhi₁,shiftedPhi₂,oracleJet₀,oracleJet₁,oracleJet₂] <;>
    fun_prop (disch := positivity)

theorem continuousAt_integratedSaddleJet_parameters (i : Fin 3) (q : ℝ × ℝ × ℝ)
    (hw : q.2.2 ∈ Ioo 0 1) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ integratedSaddleJet i q.1 q.2.1 q.2.2) q := by
  let A := |q.1|+1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hW : ∀ᶠ y : ℝ × ℝ × ℝ in 𝓝 q, y.2.2 ∈ Ioo (0:ℝ) 1 :=
    (continuous_snd.comp continuous_snd).continuousAt.eventually (isOpen_Ioo.mem_nhds hw)
  have hQ : ∀ᶠ y : ℝ × ℝ × ℝ in 𝓝 q, |y.1| ≤ A := by
    have hc : ContinuousAt (fun y : ℝ × ℝ × ℝ ↦ |y.1|) q := continuous_fst.abs.continuousAt
    have hr : |q.1| ∈ Iio A := by change |q.1| < A; dsimp [A]; linarith
    have h := hc.eventually (isOpen_Iio.mem_nhds hr)
    exact h.mono fun y hy ↦ le_of_lt hy
  change Tendsto (fun y : ℝ × ℝ × ℝ ↦ ∫ p, saddleLossKernel i y.1 y.2.1 y.2.2 p ∂gaussianRiskWindow)
    (𝓝 q) (𝓝 (∫ p, saddleLossKernel i q.1 q.2.1 q.2.2 p ∂gaussianRiskWindow))
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun p ↦ gaussianJetEnvelope A p.2)
  · exact hW.mono fun y hy ↦ (measurable_saddleLossKernel _ _ _ _ hy).aestronglyMeasurable
  · filter_upwards [hW,hQ] with y hw' hq'
    filter_upwards [gaussianRiskWindow_date] with p hp
    exact saddleLossKernel_norm_le i hw' ⟨hp.1.le,hp.2⟩ hq'
  · exact gaussianJetEnvelope_prod_integrable hA
  · exact Eventually.of_forall fun p ↦ continuousAt_saddleLossKernel_parameters i p q hw

theorem continuousAt_J_parameters (q : ℝ × ℝ × ℝ) (hw : q.2.2 ∈ Ioo 0 1) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ J q.1 q.2.1 q.2.2) q := by
  have he : (fun q : ℝ × ℝ × ℝ ↦ integratedSaddleJet 0 q.1 q.2.1 q.2.2) =ᶠ[𝓝 q]
      (fun q : ℝ × ℝ × ℝ ↦ J q.1 q.2.1 q.2.2) := by
    apply ((continuous_snd.comp continuous_snd).continuousAt.eventually (isOpen_Ioo.mem_nhds hw)).mono
    exact fun y hy ↦ integratedSaddleJet_zero_eq_J _ _ _ hy
  exact (continuousAt_integratedSaddleJet_parameters 0 q hw).congr he

#print axioms continuousAt_integratedSaddleJet_parameters
#print axioms continuousAt_J_parameters
end
end MathProofs.SequentialRobustLearning
