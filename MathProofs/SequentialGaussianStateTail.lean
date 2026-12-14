import MathProofs.SequentialGaussianStateError

/-! The analytic tail step in Section 3: the true two-state Gaussian error is
the positively oriented translated risk and is nonincreasing in strength. -/
open scoped Topology
open Set Filter MeasureTheory ProbabilityTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 800000

def saddleStateErrorDate (a b w s : ℝ) : ℝ :=
  ∫ z, phi z * (1/2-saddleForecast b w s (z+a*Real.sqrt s))^2

def saddleStateError (a b w : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..1, saddleStateErrorDate a b w s

theorem phi_shift_eq_PDF (m z : ℝ) : phi (z-m) = gaussianPDFReal m 1 z := by
  simp [phi,gaussianPDFReal_def,div_eq_mul_inv,mul_comm]

theorem integrable_phi_shift (m : ℝ) : Integrable (fun z ↦ phi (z-m)) := by
  simp_rw [phi_shift_eq_PDF]
  exact integrable_gaussianPDFReal _ _

theorem integrable_phi : Integrable phi := by
  simpa only [sub_zero] using integrable_phi_shift 0

theorem integral_phi : (∫ z, phi z) = 1 := by
  simp_rw [phi_eq_unitPDF]
  exact integral_gaussianPDFReal_eq_one _ one_ne_zero

theorem square_sub_le_one_of_half {d p : ℝ}
    (hd : d ∈ Icc (-(1:ℝ)/2) (1/2)) (hp : p ∈ Icc (-(1:ℝ)/2) (1/2)) :
    (p-d)^2 ≤ 1 := by
  have h1 : 0 ≤ 1-(p-d) := by linarith [hd.1,hp.2]
  have h2 : 0 ≤ 1+(p-d) := by linarith [hd.2,hp.1]
  nlinarith only [mul_nonneg h1 h2]

theorem integrable_weighted_unit_sq {F f : ℝ → ℝ}
    (hF : Integrable F) (hF₀ : ∀ z, 0 ≤ F z) (hf : Measurable f) (hB : ∀ z, (f z)^2 ≤ 1) :
    Integrable (fun z ↦ F z * (f z)^2) := by
  apply hF.mono' (hF.aestronglyMeasurable.mul (hf.aestronglyMeasurable.pow 2))
  exact Eventually.of_forall fun z ↦ by
    change ‖F z * (f z)^2‖ ≤ F z
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hF₀ z) (sq_nonneg _))]
    simpa using mul_le_mul_of_nonneg_left (hB z) (hF₀ z)

private theorem saddle_row_continuous (b w s : ℝ) (hw : w ∈ Ioo 0 1) :
    Continuous (saddleForecast b w s) := by
  unfold saddleForecast
  refine Continuous.div (by fun_prop) (by fun_prop) (fun z ↦ ?_)
  have he : 0 ≤ (1-w)/w*Real.exp (b^2*s/2) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le) (Real.exp_nonneg _)
  linarith [Real.cosh_pos (b*Real.sqrt s*z)]

private theorem saddle_row_sq_bound (b w s z : ℝ) (hw : w ∈ Ioo 0 1) {p : ℝ}
    (hp : p ∈ Icc (-(1:ℝ)/2) (1/2)) :
    (p-saddleForecast b w s z)^2 ≤ 1 :=
  square_sub_le_one_of_half (saddleForecast_bounded b w s z hw) hp

theorem saddleStateErrorDate_bounds (a b w s : ℝ) (hw : w ∈ Ioo 0 1) :
    saddleStateErrorDate a b w s ∈ Icc 0 1 := by
  have hB z := saddle_row_sq_bound b w s (z+a*Real.sqrt s) hw (p := 1/2) (by norm_num)
  have hi := integrable_weighted_unit_sq (f := fun z ↦ 1/2-saddleForecast b w s (z+a*Real.sqrt s))
    integrable_phi
    (fun z ↦ (phi_pos z).le)
    (measurable_const.sub ((saddle_row_continuous b w s hw).comp (continuous_id.add continuous_const)).measurable)
    hB
  refine ⟨integral_nonneg (fun z ↦ mul_nonneg (phi_pos z).le (sq_nonneg _)),?_⟩
  rw [saddleStateErrorDate]
  nth_rw 2 [←integral_phi]
  refine integral_mono hi integrable_phi ?_
  intro z
  simpa using mul_le_mul_of_nonneg_left (hB z) (phi_pos z).le

private theorem measurable_saddleStateErrorDate (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    Measurable (saddleStateErrorDate a b w) := by
  have hC : Continuous (fun p : ℝ × ℝ ↦ phi p.2*(1/2-saddleForecast b w p.1 (p.2+a*Real.sqrt p.1))^2) := by
    have hS := continuous_saddleForecast b w hw
    have hP : Continuous (fun z : ℝ ↦ phi z) := by unfold phi; fun_prop
    fun_prop
  exact hC.stronglyMeasurable.integral_prod_right'.measurable

theorem intervalIntegrable_saddleStateErrorDate (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    IntervalIntegrable (saddleStateErrorDate a b w) volume (0:ℝ) 1 := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
  exact (integrable_const (1:ℝ)).mono' (measurable_saddleStateErrorDate a b w hw).aestronglyMeasurable
    (Eventually.of_forall fun s ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (saddleStateErrorDate_bounds a b w s hw).1]
      exact (saddleStateErrorDate_bounds a b w s hw).2)

theorem saddleStateErrorDate_eq_joint (a b w s : ℝ) (hw : w ∈ Ioo 0 1) :
    saddleStateErrorDate a b w s =
      ∫ z, (phi (z-a*Real.sqrt s)*(1/2-saddleForecast b w s z)^2 +
        phi (z+a*Real.sqrt s)*(-(1:ℝ)/2-saddleForecast b w s z)^2)/2 := by
  let u := a*Real.sqrt s
  let P (z : ℝ) := phi (z-u)*(1/2-saddleForecast b w s z)^2
  let N (z : ℝ) := phi (z+u)*(-(1:ℝ)/2-saddleForecast b w s z)^2
  have hP : Integrable P := integrable_weighted_unit_sq (integrable_phi_shift u)
    (fun z ↦ (phi_pos _).le) (measurable_const.sub (saddle_row_continuous b w s hw).measurable)
    (fun z ↦ saddle_row_sq_bound b w s z hw (by norm_num))
  have hN : Integrable N := integrable_weighted_unit_sq
    (by simpa only [sub_neg_eq_add] using integrable_phi_shift (-u))
    (fun z ↦ (phi_pos _).le) (measurable_const.sub (saddle_row_continuous b w s hw).measurable)
    (fun z ↦ saddle_row_sq_bound b w s z hw (by norm_num))
  have hm : (∫ z, N z) = ∫ z, P z := by
    rw [←integral_neg_eq_self N]
    apply integral_congr_ae
    exact Eventually.of_forall fun z ↦ by
      dsimp [N,P]
      rw [show -z+u = -(z-u) by ring,phi_even,saddleForecast_odd]
      ring
  have hp : saddleStateErrorDate a b w s = ∫ z, P z := by
    rw [← integral_add_right_eq_self P u]
    apply integral_congr_ae
    exact Eventually.of_forall fun z ↦ by dsimp [P,u]; rw [add_sub_cancel_right]
  change _ = ∫ z, (P z+N z)/2
  rw [hp,integral_div,integral_add hP hN,hm]
  ring

theorem saddleStateError_antitone {a a' b w : ℝ} (ha : a ≤ a') (hb : 0 ≤ b) (hw : w ∈ Ioo 0 1) :
    saddleStateError a' b w ≤ saddleStateError a b w := by
  apply intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_saddleStateErrorDate a' b w hw) (intervalIntegrable_saddleStateErrorDate a b w hw)
  intro s _
  have hM (t : ℝ) : Integrable (fun z ↦ phi z*(1/2-saddleForecast b w s (z+t*Real.sqrt s))^2) :=
    integrable_weighted_unit_sq
      integrable_phi
      (fun z ↦ (phi_pos z).le)
      (measurable_const.sub ((saddle_row_continuous b w s hw).comp (continuous_id.add continuous_const)).measurable)
      (fun z ↦ saddle_row_sq_bound b w s _ hw (by norm_num))
  exact integral_mono (hM a') (hM a) fun z ↦
    mul_le_mul_of_nonneg_left (saddleReport_shift_stateError a a' b w s z ha hb hw.1 hw.2) (phi_pos z).le

theorem J_le_saddleStateError (a b w : ℝ) (hw : w ∈ Ioo 0 1) :
    J a b w ≤ saddleStateError a b w := by
  let f (s : ℝ) := ∫ z, gaussianMarginal a s z * (gaussianOracle a s z-saddleForecast b w s z)^2
  change (∫ s in (0:ℝ)..1, f s) ≤ _
  by_cases hf : IntervalIntegrable f volume (0:ℝ) 1
  · apply intervalIntegral.integral_mono_on zero_le_one hf (intervalIntegrable_saddleStateErrorDate a b w hw)
    intro s hs
    rw [saddleStateErrorDate_eq_joint _ _ _ _ hw]
    have hSq (z : ℝ) :
        (gaussianOracle a s z-saddleForecast b w s z)^2 ≤ 1 :=
      square_sub_le_one_of_half (saddleForecast_bounded b w s z hw) (gaussianOracle_bounded a s z)
    have hO : Measurable (gaussianOracle a s) := by
      unfold gaussianOracle
      have hT : Continuous Real.tanh := by
        rw [show Real.tanh = (fun z : ℝ ↦ Real.sinh z / Real.cosh z) from funext Real.tanh_eq_sinh_div_cosh]
        exact Real.continuous_sinh.div Real.continuous_cosh (fun x ↦ (Real.cosh_pos x).ne')
      fun_prop
    have hFin := integrable_weighted_unit_sq (gaussianMarginal_integrable a s hs.1)
      (fun z ↦ (gaussianMarginal_pos a s z).le)
      (hO.sub (saddle_row_continuous b w s hw).measurable) hSq
    have hIp : Integrable (fun z ↦ phi (z-a*Real.sqrt s)*(1/2-saddleForecast b w s z)^2) :=
      integrable_weighted_unit_sq (integrable_phi_shift _)
        (fun z ↦ (phi_pos _).le) (measurable_const.sub (saddle_row_continuous b w s hw).measurable)
        (fun z ↦ saddle_row_sq_bound b w s z hw (by norm_num))
    have hIm : Integrable (fun z ↦ phi (z+a*Real.sqrt s)*(-(1:ℝ)/2-saddleForecast b w s z)^2) :=
      integrable_weighted_unit_sq (by simpa only [sub_neg_eq_add] using integrable_phi_shift (-(a*Real.sqrt s)))
        (fun z ↦ (phi_pos _).le) (measurable_const.sub (saddle_row_continuous b w s hw).measurable)
        (fun z ↦ saddle_row_sq_bound b w s z hw (by norm_num))
    exact integral_mono hFin ((hIp.add hIm).div_const 2)
      (fun z ↦ gaussian_oracle_risk_le_state_pointwise a s z _ hs.1)
  · rw [intervalIntegral.integral_undef hf]
    exact intervalIntegral.integral_nonneg_of_forall zero_le_one
      (fun s ↦ (saddleStateErrorDate_bounds a b w s hw).1)

theorem J_tail_of_state_error {a a₀ b w v : ℝ} (ha : a₀ ≤ a) (hb : 0 ≤ b) (hw : w ∈ Ioo 0 1)
    (h : saddleStateError a₀ b w < v) : J a b w < v :=
  (J_le_saddleStateError a b w hw).trans_lt ((saddleStateError_antitone ha hb hw).trans_lt h)

#print axioms saddleStateErrorDate_eq_joint
#print axioms saddleStateError_antitone
#print axioms J_le_saddleStateError
#print axioms J_tail_of_state_error
end
end MathProofs.SequentialRobustLearning
