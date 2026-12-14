import MathProofs.SequentialGaussianJetBounds
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiate the actual two-dimensional Gaussian sequential risk
twice. The constant-in-training-parameter interpretation is explicit. -/
open scoped Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1200000

def gaussianRiskWindow : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (0:ℝ) 1)).prod volume

def saddleLossKernel (i : Fin 3) (a b w : ℝ) (p : ℝ × ℝ) : ℝ :=
  let u := Real.sqrt p.1
  let d := saddleForecast b w p.1 p.2
  if i = 0 then lossJet₀ u a p.2 d / 2
  else if i = 1 then lossJet₁ u a p.2 d / 2
  else lossJet₂ u a p.2 d / 2

def integratedSaddleJet (i : Fin 3) (a b w : ℝ) : ℝ :=
  ∫ p, saddleLossKernel i a b w p ∂gaussianRiskWindow

theorem gaussianRiskWindow_date :
    ∀ᵐ p ∂gaussianRiskWindow, p.1 ∈ Ioc (0:ℝ) 1 := by
  rw [gaussianRiskWindow,Measure.ae_prod_iff_ae_ae (measurable_fst (show MeasurableSet (Ioc (0:ℝ) 1) from measurableSet_Ioc))]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
  exact Eventually.of_forall fun _ ↦ hs

theorem measurable_saddleLossKernel (i : Fin 3) (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    Measurable (saddleLossKernel i a b w) := by
  have hT : Measurable Real.tanh := by
    rw [show Real.tanh = (fun z : ℝ ↦ Real.sinh z / Real.cosh z) from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
  have hS : Measurable (fun p : ℝ × ℝ ↦ saddleForecast b w p.1 p.2) :=
    (continuous_saddleForecast b w hw).measurable
  have hP : Measurable phi := by
    refine Continuous.measurable ?_
    unfold phi
    fun_prop
  unfold saddleLossKernel
  split_ifs <;> simp only [lossJet₀, lossJet₁, lossJet₂, observationJet₀, observationJet₁, observationJet₂,
    shiftedPhi, shiftedPhi₁, shiftedPhi₂, oracleJet₀, oracleJet₁, oracleJet₂] <;> fun_prop

theorem saddleLossKernel_norm_le (i : Fin 3) {a b w s z A : ℝ} (hw : w ∈ Ioo 0 1)
    (hs : s ∈ Icc 0 1) (ha : |a| ≤ A) :
    ‖saddleLossKernel i a b w (s,z)‖ ≤ gaussianJetEnvelope A z := by
  have hu : |Real.sqrt s| ≤ 1 := by simpa [abs_of_nonneg (Real.sqrt_nonneg s)] using Real.sqrt_le_sqrt hs.2
  obtain ⟨H₀,H₁,H₂⟩ := lossJets_bound hu ha (saddleForecast_bounded b w s z hw)
  have hE : 0 ≤ gaussianJetEnvelope A z := by
    unfold gaussianJetEnvelope
    exact mul_nonneg (by positivity) (mul_nonneg (phi_pos _).le (Real.exp_nonneg _))
  unfold saddleLossKernel
  simp only [Prod.fst,Prod.snd]
  split_ifs <;> rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  all_goals first | linarith only [H₀,hE] | linarith only [H₁,hE] | linarith only [H₂,hE]

theorem gaussianJetEnvelope_prod_integrable {A : ℝ} (hA : 0 ≤ A) :
    Integrable (fun p : ℝ × ℝ ↦ gaussianJetEnvelope A p.2) gaussianRiskWindow := by
  unfold gaussianRiskWindow
  have hC : Integrable (fun _ : ℝ ↦ (1:ℝ)) (volume.restrict (Ioc (0:ℝ) 1)) := integrable_const 1
  simpa only [one_mul] using hC.mul_prod (gaussianJetEnvelope_integrable hA)

theorem integrable_saddleLossKernel (i : Fin 3) (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    Integrable (saddleLossKernel i a b w) gaussianRiskWindow := by
  refine (gaussianJetEnvelope_prod_integrable (abs_nonneg a)).mono'
    (measurable_saddleLossKernel _ _ _ _ hw).aestronglyMeasurable ?_
  filter_upwards [gaussianRiskWindow_date] with p hp
  exact saddleLossKernel_norm_le i hw ⟨hp.1.le,hp.2⟩ le_rfl

theorem integratedSaddleJet_zero_eq_J (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    integratedSaddleJet 0 a b w = J a b w := by
  unfold integratedSaddleJet gaussianRiskWindow
  rw [integral_prod _ (integrable_saddleLossKernel _ _ _ _ hw)]
  unfold J gaussianRisk
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    simp [saddleLossKernel]
    rw [gaussianMarginal_stateJet a s z (show 0 ≤ s from hs.1.le),gaussianOracle_stateJet,lossJet₀]
    ring

theorem saddleLossKernel_hasDerivAt_first (a b w : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun t ↦ saddleLossKernel 0 t b w p) (saddleLossKernel 1 a b w p) a := by
  simpa [saddleLossKernel] using ((lossJet₀_deriv (Real.sqrt p.1) a p.2 (saddleForecast b w p.1 p.2)).div_const 2)

theorem saddleLossKernel_hasDerivAt_second (a b w : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun t ↦ saddleLossKernel 1 t b w p) (saddleLossKernel 2 a b w p) a := by
  simpa [saddleLossKernel] using ((lossJet₁_deriv (Real.sqrt p.1) a p.2 (saddleForecast b w p.1 p.2)).div_const 2)

private theorem integratedSaddleJet_hasDerivAt {i j : Fin 3} (a b w : ℝ) (hw : w ∈ Ioo 0 1)
    (hD : ∀ t p, HasDerivAt (fun x ↦ saddleLossKernel i x b w p) (saddleLossKernel j t b w p) t) :
    HasDerivAt (fun x ↦ integratedSaddleJet i x b w) (integratedSaddleJet j a b w) a := by
  let A := |a|+1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianRiskWindow)
    (bound := fun p : ℝ × ℝ ↦ gaussianJetEnvelope A p.2)
    (ε := (1:ℝ)) (by norm_num) (Eventually.of_forall fun x ↦
      (measurable_saddleLossKernel i x b w hw).aestronglyMeasurable)
    (integrable_saddleLossKernel i a b w hw)
    (measurable_saddleLossKernel j a b w hw).aestronglyMeasurable
    ?_ (gaussianJetEnvelope_prod_integrable hA) (Eventually.of_forall fun p t _ ↦ hD t p)).2
  filter_upwards [gaussianRiskWindow_date] with p hp t ht
  have hb : |t| ≤ A := by
    rw [Metric.mem_ball,Real.dist_eq] at ht
    refine (le_of_eq (show |t| = |(t-a)+a| by ring_nf)).trans ((abs_add_le ..).trans ?_)
    dsimp [A]
    linarith only [ht]
  exact saddleLossKernel_norm_le j hw ⟨hp.1.le,hp.2⟩ hb

theorem hasDerivAt_J_eval (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    HasDerivAt (fun t ↦ J t b w) (integratedSaddleJet 1 a b w) a := by
  simp_rw [← fun t ↦ integratedSaddleJet_zero_eq_J t b w hw]
  exact integratedSaddleJet_hasDerivAt a b w hw (fun t p ↦ saddleLossKernel_hasDerivAt_first t b w p)

theorem hasDerivAt_deriv_J_eval (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    HasDerivAt (deriv (fun t ↦ J t b w)) (integratedSaddleJet 2 a b w) a := by
  have he : deriv (fun t ↦ J t b w) = (fun t ↦ integratedSaddleJet 1 t b w) :=
    funext fun t ↦ (hasDerivAt_J_eval t b w hw).deriv
  rw [he]
  exact integratedSaddleJet_hasDerivAt a b w hw (fun t p ↦ saddleLossKernel_hasDerivAt_second t b w p)

#print axioms integratedSaddleJet_zero_eq_J
#print axioms hasDerivAt_J_eval
#print axioms hasDerivAt_deriv_J_eval
end
end MathProofs.SequentialRobustLearning
