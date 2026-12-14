import MathProofs.SequentialShiftedStateIntegratedW35

open Set MeasureTheory Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 2500000

private theorem zeroForecast (s z : ℝ) : saddleForecast 0 (1/2) s z = 0 := by
  simp [saddleForecast]

private theorem stateErrorZero (a : ℝ) : saddleStateError a 0 (1/2) = 1/4 := by
  have h (s : ℝ) : saddleStateErrorDate a 0 (1/2) s = 1/4 := by
    simp only [saddleStateErrorDate,zeroForecast,sub_zero]
    rw [integral_mul_const,integral_phi]
    norm_num
  simp only [saddleStateError,h,intervalIntegral.integral_const]
  norm_num

private def pointStateLoss (a s z d : ℝ) : ℝ :=
  (phi (z-a*Real.sqrt s)*(1/2-d)^2 + phi (z+a*Real.sqrt s)*(-(1:ℝ)/2-d)^2)/2

private theorem stateContrast (a s z d : ℝ) (hs : 0 ≤ s) :
    pointStateLoss a s z d-pointStateLoss a s z 0 =
      gaussianMarginal a s z*(gaussianOracle a s z-d)^2 -
      gaussianMarginal a s z*(gaussianOracle a s z-0)^2 := by
  obtain ⟨hm,ho⟩ := gaussian_joint_oracle a s z hs
  unfold pointStateLoss
  rw [hm,ho]
  let p := phi (z-a*Real.sqrt s)
  let q := phi (z+a*Real.sqrt s)
  change (p*(1/2-d)^2+q*(-(1:ℝ)/2-d)^2)/2 -
    (p*(1/2-0)^2+q*(-(1:ℝ)/2-0)^2)/2 =
    (p+q)/2*(weightedMean p q (1/2) (-(1:ℝ)/2)-d)^2 -
    (p+q)/2*(weightedMean p q (1/2) (-(1:ℝ)/2)-0)^2
  have hp : 0 < p := phi_pos _
  have hq : 0 < q := phi_pos _
  rw [weighted_square_decomposition p q _ _ d (add_pos hp hq).ne',
      weighted_square_decomposition p q _ _ 0 (add_pos hp hq).ne']
  ring

private def dateRisk (a b w s : ℝ) : ℝ :=
  ∫ z, gaussianMarginal a s z*(gaussianOracle a s z-saddleForecast b w s z)^2

private theorem continuous_oracle_row (a s : ℝ) : Continuous (gaussianOracle a s) := by
  have hT : Continuous Real.tanh := by
    rw [show Real.tanh = (fun z : ℝ ↦ Real.sinh z/Real.cosh z) from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun x ↦ (Real.cosh_pos x).ne')
  unfold gaussianOracle
  fun_prop

private theorem risk_row_integrable (a b w s : ℝ) (hs : 0 ≤ s) (hw : w ∈ Ioo 0 1) :
    Integrable (fun z ↦ gaussianMarginal a s z*(gaussianOracle a s z-saddleForecast b w s z)^2) := by
  have hD := (continuous_saddleForecast b w hw).comp (by fun_prop : Continuous (fun z : ℝ ↦ (s,z)))
  exact integrable_weighted_unit_sq (gaussianMarginal_integrable a s hs)
    (fun z ↦ (gaussianMarginal_pos a s z).le)
    ((continuous_oracle_row a s).sub hD).measurable
    (fun z ↦ square_sub_le_one_of_half (saddleForecast_bounded b w s z hw) (gaussianOracle_bounded a s z))

private theorem state_row_integrable (a b w s : ℝ) (hw : w ∈ Ioo 0 1) :
    Integrable (fun z ↦ pointStateLoss a s z (saddleForecast b w s z)) := by
  have hD := (continuous_saddleForecast b w hw).comp (by fun_prop : Continuous (fun z : ℝ ↦ (s,z)))
  have hp := integrable_weighted_unit_sq (integrable_phi_shift (a*Real.sqrt s))
    (fun z ↦ (phi_pos _).le) (measurable_const.sub hD.measurable)
    (fun z ↦ square_sub_le_one_of_half (saddleForecast_bounded b w s z hw) (by norm_num : (1:ℝ)/2 ∈ _))
  have hm := integrable_weighted_unit_sq (integrable_phi_shift (-(a*Real.sqrt s)))
    (fun z ↦ (phi_pos _).le) (measurable_const.sub hD.measurable)
    (fun z ↦ square_sub_le_one_of_half (saddleForecast_bounded b w s z hw) (by norm_num : -(1:ℝ)/2 ∈ _))
  simpa only [pointStateLoss,sub_neg_eq_add] using (hp.add hm).div_const 2

private theorem dateRisk_integrable (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    IntervalIntegrable (dateRisk a b w) volume (0:ℝ) 1 := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
  have hi := (integrable_saddleLossKernel 0 a b w hw).integral_prod_left
  apply hi.congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    simp [saddleLossKernel]
    rw [gaussianMarginal_stateJet a s z (show 0 ≤ s from hs.1.le),gaussianOracle_stateJet,lossJet₀]
    ring

private theorem dateRisk_stateContrast (a b w s : ℝ) (hs : 0 ≤ s) (hw : w ∈ Ioo 0 1) :
    saddleStateErrorDate a b w s-saddleStateErrorDate a 0 (1/2) s =
      dateRisk a b w s-dateRisk a 0 (1/2) s := by
  have h0 : (1:ℝ)/2 ∈ Ioo 0 1 := by norm_num
  rw [saddleStateErrorDate_eq_joint _ _ _ _ hw,saddleStateErrorDate_eq_joint _ _ _ _ h0,dateRisk,dateRisk]
  change (∫ z, pointStateLoss a s z (saddleForecast b w s z)) -
    (∫ z, pointStateLoss a s z (saddleForecast 0 (1/2) s z)) = _
  rw [←integral_sub (state_row_integrable a b w s hw) (state_row_integrable a 0 (1/2) s h0),
      ←integral_sub (risk_row_integrable a b w s hs hw) (risk_row_integrable a 0 (1/2) s hs h0)]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    simp only [zeroForecast]
    exact stateContrast a s z (saddleForecast b w s z) hs

theorem jointRiskSplit (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    J a b w = J a 0 (1/2)+saddleStateError a b w-1/4 := by
  have hh : (1:ℝ)/2 ∈ Ioo 0 1 := by norm_num
  have h : saddleStateError a b w-saddleStateError a 0 (1/2) =
      J a b w-J a 0 (1/2) := by
    unfold saddleStateError
    change _ = (∫ s in (0:ℝ)..1,dateRisk a b w s)-(∫ s in (0:ℝ)..1,dateRisk a 0 (1/2) s)
    rw [←intervalIntegral.integral_sub (intervalIntegrable_saddleStateErrorDate a b w hw)
      (intervalIntegrable_saddleStateErrorDate a 0 (1/2) hh),
      ←intervalIntegral.integral_sub (dateRisk_integrable a b w hw) (dateRisk_integrable a 0 (1/2) hh)]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    exact dateRisk_stateContrast a b w s hs.1 hw
  rw [stateErrorZero] at h
  linarith only [h]

theorem jointRiskSplit_first (a b w : ℝ) (hb : 0 ≤ b) (hw : w ∈ Ioo 0 1) :
    integratedSaddleJet 1 a b w = integratedSaddleJet 1 a 0 (1/2) -
      (∫ p, negShiftStateDensity a b w p ∂halfStateWindow) := by
  have hF := (hasDerivAt_J_eval a 0 (1/2) (by norm_num)).add
    (saddleStateError_hasDerivAt_shift a b w hb hw) |>.sub_const (1/4)
  have he : (fun t ↦ J t b w) = (fun t ↦ J t 0 (1/2)+saddleStateError t b w-1/4) :=
    funext fun t ↦ jointRiskSplit t b w hw
  have hJ := hasDerivAt_J_eval a b w hw
  rw [he] at hJ
  have h := hJ.unique hF
  simpa only [integral_neg,sub_eq_add_neg] using h

#print axioms jointRiskSplit
#print axioms jointRiskSplit_first
end
end MathProofs.SequentialRobustLearning
