import MathProofs.SequentialGaussianIntegratedJets
import MathProofs.SequentialGaussianStateTail

/-! Outward integration on the positive observation half-line, with exact
reflection symmetry of all three derivatives and of the state error. -/
open scoped Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem shiftedPhi_reflect (q a z : ℝ) : shiftedPhi q a (-z) = shiftedPhi (-q) a z := by
  unfold shiftedPhi
  rw [show -z-q*a = -(z-(-q)*a) by ring,phi_even]

theorem shiftedPhi₁_reflect (q a z : ℝ) : shiftedPhi₁ q a (-z) = shiftedPhi₁ (-q) a z := by
  unfold shiftedPhi₁
  rw [shiftedPhi_reflect]
  ring

theorem shiftedPhi₂_reflect (q a z : ℝ) : shiftedPhi₂ q a (-z) = shiftedPhi₂ (-q) a z := by
  unfold shiftedPhi₂
  rw [shiftedPhi_reflect]
  ring

theorem observationJet₀_even (u a z : ℝ) : observationJet₀ u a (-z) = observationJet₀ u a z := by
  simp only [observationJet₀,shiftedPhi_reflect,neg_neg]; ac_rfl
theorem observationJet₁_even (u a z : ℝ) : observationJet₁ u a (-z) = observationJet₁ u a z := by
  simp only [observationJet₁,shiftedPhi₁_reflect,neg_neg]; ac_rfl
theorem observationJet₂_even (u a z : ℝ) : observationJet₂ u a (-z) = observationJet₂ u a z := by
  simp only [observationJet₂,shiftedPhi₂_reflect,neg_neg]; ac_rfl

theorem oracleJet₀_odd (k a : ℝ) : oracleJet₀ (-k) a = -oracleJet₀ k a := by
  simp [oracleJet₀,neg_mul,Real.tanh_neg,neg_div]
theorem oracleJet₁_odd (k a : ℝ) : oracleJet₁ (-k) a = -oracleJet₁ k a := by
  simp [oracleJet₁,neg_mul,neg_div]
theorem oracleJet₂_odd (k a : ℝ) : oracleJet₂ (-k) a = -oracleJet₂ k a := by
  simp [oracleJet₂,neg_mul,Real.tanh_neg,neg_div]

theorem saddleLossKernel_even (i : Fin 3) (a b w s z : ℝ) :
    saddleLossKernel i a b w (s,-z) = saddleLossKernel i a b w (s,z) := by
  unfold saddleLossKernel
  split_ifs <;> simp only [Prod.fst,Prod.snd,saddleForecast_odd,lossJet₀,lossJet₁,lossJet₂,
    observationJet₀_even,observationJet₁_even,observationJet₂_even,mul_neg,
    oracleJet₀_odd,oracleJet₁_odd,oracleJet₂_odd] <;> ring

theorem integral_even_eq_two_pos {f : ℝ → ℝ} (hf : Integrable f) (he : ∀ x, f (-x) = f x) :
    (∫ x, f x) = 2*∫ x in Ioi (0:ℝ), f x := by
  have hneg := integral_comp_neg_Ioi (f := f) (c := (0:ℝ))
  simp only [he,neg_zero] at hneg
  have H := integral_add_compl (s := Ioi (0:ℝ)) measurableSet_Ioi hf
  rw [compl_Ioi] at H
  linarith only [H,hneg]

theorem integratedSaddleJet_halfLine (i : Fin 3) (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    integratedSaddleJet i a b w =
      ∫ s in (0:ℝ)..1, (∫ z in Ioi (0:ℝ), 2*saddleLossKernel i a b w (s,z)) := by
  have h := integrable_saddleLossKernel i a b w hw
  unfold integratedSaddleJet gaussianRiskWindow at *
  rw [integral_prod _ h,intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [h.prod_right_ae] with s hs
  rw [integral_even_eq_two_pos hs (saddleLossKernel_even i a b w s),integral_const_mul]

def jointSaddleStateErrorKernel (a b w s z : ℝ) : ℝ :=
  (phi (z-a*Real.sqrt s)*(1/2-saddleForecast b w s z)^2 +
    phi (z+a*Real.sqrt s)*(-(1:ℝ)/2-saddleForecast b w s z)^2)/2

theorem jointSaddleStateErrorKernel_even (a b w s z : ℝ) :
    jointSaddleStateErrorKernel a b w s (-z) = jointSaddleStateErrorKernel a b w s z := by
  unfold jointSaddleStateErrorKernel
  rw [show -z-a*Real.sqrt s = -(z+a*Real.sqrt s) by ring,
      show -z+a*Real.sqrt s = -(z-a*Real.sqrt s) by ring,phi_even,phi_even,saddleForecast_odd]
  ring

theorem jointSaddleStateErrorKernel_integrable (a b w s : ℝ) (hw : w ∈ Ioo 0 1) :
    Integrable (jointSaddleStateErrorKernel a b w s) := by
  have h : Continuous (fun z : ℝ ↦ (s,z)) := continuous_const.prodMk continuous_id
  have hS := ((continuous_saddleForecast b w hw).comp h).measurable
  change Measurable (saddleForecast b w s) at hS
  have h₁ := integrable_weighted_unit_sq (integrable_phi_shift (a*Real.sqrt s))
    (fun z ↦ (phi_pos _).le) (measurable_const.sub hS)
    (fun z ↦ square_sub_le_one_of_half (saddleForecast_bounded b w s z hw)
      (p := (1:ℝ)/2) (by norm_num))
  have h₂ := integrable_weighted_unit_sq (integrable_phi_shift (-(a*Real.sqrt s)))
    (fun z ↦ (phi_pos _).le) (measurable_const.sub hS)
    (fun z ↦ square_sub_le_one_of_half (saddleForecast_bounded b w s z hw)
      (p := -(1:ℝ)/2) (by norm_num))
  simpa only [sub_neg_eq_add,jointSaddleStateErrorKernel] using (h₁.add h₂).div_const 2

theorem saddleStateError_halfLine (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    saddleStateError a b w =
      ∫ s in (0:ℝ)..1, (∫ z in Ioi (0:ℝ), 2*jointSaddleStateErrorKernel a b w s z) := by
  apply intervalIntegral.integral_congr
  intro s _
  rw [saddleStateErrorDate_eq_joint _ _ _ _ hw]
  change (∫ z, jointSaddleStateErrorKernel a b w s z) =
    (∫ z in Ioi (0:ℝ), 2*jointSaddleStateErrorKernel a b w s z)
  rw [integral_even_eq_two_pos (jointSaddleStateErrorKernel_integrable a b w s hw)
    (jointSaddleStateErrorKernel_even a b w s),integral_const_mul]

#print axioms integratedSaddleJet_halfLine
#print axioms saddleStateError_halfLine
end
end MathProofs.SequentialRobustLearning
