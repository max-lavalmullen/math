import MathProofs.SequentialGaussianRepeated

/-! The one-date minimax value is strictly above the cumulative Bayes
value of the two-contact prior, without assuming one-date attainment. -/
open scoped Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 800000

private theorem shiftedSq_continuous (a b w m : ℝ) (hw : w ∈ Ioo 0 1) :
    Continuous (fun s : ℝ ↦ ∫ z, phi z *
      (gaussianOracle a s (z+m*Real.sqrt s)-saddleForecast b w s (z+m*Real.sqrt s))^2) := by
  have hO : Continuous (Function.uncurry (gaussianOracle a)) := by
    change Continuous (fun p : ℝ × ℝ ↦ Real.tanh (a * √p.1 * p.2) / 2)
    simp only [Real.tanh_eq_sinh_div_cosh]
    refine Continuous.div_const (Continuous.div (by fun_prop) (by fun_prop) ?_) _
    exact fun _ ↦ (Real.cosh_pos _).ne'
  have hD := continuous_saddleForecast b w hw
  have hP : Continuous phi := by unfold phi; fun_prop
  have hC : Continuous (fun p : ℝ × ℝ ↦
    phi p.2*(gaussianOracle a p.1 (p.2+m*Real.sqrt p.1)-
      saddleForecast b w p.1 (p.2+m*Real.sqrt p.1))^2) := by
    have hT : Continuous (fun p : ℝ × ℝ ↦ (p.1,p.2+m*Real.sqrt p.1)) := by fun_prop
    exact (hP.comp continuous_snd).mul (((hO.comp hT).sub (hD.comp hT)).pow 2)
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_integral_filter_of_dominated_convergence (bound := phi)
  · exact Eventually.of_forall fun t ↦
      (hC.comp ((continuous_const : Continuous (fun _ : ℝ ↦ t)).prodMk continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun t ↦ Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (phi_pos _).le (sq_nonneg _))]
      have h := square_sub_le_one_of_half (saddleForecast_bounded b w t (z+m*Real.sqrt t) hw)
        (gaussianOracle_bounded a t (z+m*Real.sqrt t))
      simpa using mul_le_mul_of_nonneg_left h (phi_pos _).le
  · exact integrable_phi
  · exact Eventually.of_forall fun z ↦
      (hC.comp ((continuous_id : Continuous (id : ℝ → ℝ)).prodMk
        (continuous_const : Continuous (fun _ : ℝ ↦ z)))).continuousAt

private theorem translate_phi_weighted (m : ℝ) (F : ℝ → ℝ) :
    (∫ z, phi z * F (z+m)) = ∫ z, phi (z-m)*F z := by
  let P := fun z ↦ phi (z-m)*F z
  change _ = ∫ z, P z
  rw [←integral_add_right_eq_self P m]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by dsimp [P]; rw [add_sub_cancel_right]

private theorem mixture_translate_weighted (a s : ℝ) (hs : 0 ≤ s)
    {F : ℝ → ℝ} (hF : Measurable F) (h0 : ∀ z, 0 ≤ F z) (h1 : ∀ z, F z ≤ 1) :
    (∫ z, gaussianMarginal a s z * F z) =
      ((∫ z, phi z * F (z+a*Real.sqrt s)) + (∫ z, phi z * F (z+(-a)*Real.sqrt s)))/2 := by
  let m := a*Real.sqrt s
  let P := fun z ↦ phi (z-m)*F z
  let N := fun z ↦ phi (z-(-m))*F z
  have hI (x : ℝ) : Integrable (fun z ↦ phi (z-x)*F z) := by
    apply (integrable_phi_shift x).mono'
      ((integrable_phi_shift x).aestronglyMeasurable.mul hF.aestronglyMeasurable)
    exact Eventually.of_forall fun z ↦ by
      change ‖phi (z-x)*F z‖ ≤ phi (z-x)
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (phi_pos _).le (h0 z))]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (h1 z) (phi_pos _).le
  have hP : Integrable P := hI m
  have hN : Integrable N := hI (-m)
  rw [show (-a)*Real.sqrt s = -m by rw [neg_mul],
    translate_phi_weighted m F,translate_phi_weighted (-m) F]
  change _ = ((∫ z,P z)+(∫ z,N z))/2
  rw [←integral_add hP hN,←integral_div]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  change gaussianMarginal a s z*F z = (P z+N z)/2
  rw [(gaussian_joint_oracle a s z hs).1]
  dsimp only [P,N]
  rw [sub_neg_eq_add]
  ring

private theorem contact_sq_measurable_row (a b w s : ℝ) (hw : w ∈ Ioo 0 1) :
    Measurable (fun z ↦ (gaussianOracle a s z-saddleForecast b w s z)^2) := by
  have hO : Continuous (gaussianOracle a s) := by
    unfold gaussianOracle
    simp only [Real.tanh_eq_sinh_div_cosh]
    refine Continuous.div_const (Continuous.div (by fun_prop) (by fun_prop) ?_) _
    exact fun _ ↦ (Real.cosh_pos _).ne'
  have hD : Continuous (saddleForecast b w s) := by
    unfold saddleForecast
    refine Continuous.div (by fun_prop) (by fun_prop) (fun z ↦ ?_)
    have he : 0 ≤ (1-w)/w*Real.exp (b^2*s/2) :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le) (Real.exp_nonneg _)
    linarith [Real.cosh_pos (b*Real.sqrt s*z)]
  exact ((hO.sub hD).pow 2).measurable

private theorem shiftedSq_eq (a b w s : ℝ) (hs : 0 ≤ s) (hw : w ∈ Ioo 0 1) :
    weightedSqDate a (gaussianOracle a) (saddleForecast b w) s =
    ((∫ z, phi z * (gaussianOracle a s (z+a*Real.sqrt s)-
      saddleForecast b w s (z+a*Real.sqrt s))^2) +
     (∫ z, phi z * (gaussianOracle a s (z+(-a)*Real.sqrt s)-
      saddleForecast b w s (z+(-a)*Real.sqrt s))^2))/2 :=
  mixture_translate_weighted a s hs (contact_sq_measurable_row a b w s hw)
    (fun _ ↦ sq_nonneg _) (fun z ↦ square_sub_le_one_of_half
      (saddleForecast_bounded b w s z hw) (gaussianOracle_bounded a s z))

theorem contact_bayes_date_continuousOn (b w : ℝ) (hw : w ∈ Ioo 0 1) :
    ContinuousOn (fun s ↦ (1-w)*weightedSqDate 0 (gaussianOracle 0) (saddleForecast b w) s
        + w*weightedSqDate b (gaussianOracle b) (saddleForecast b w) s) (Ici 0) := by
  have hc (a : ℝ) : ContinuousOn (weightedSqDate a (gaussianOracle a) (saddleForecast b w)) (Ici 0) := by
    have hC := ((shiftedSq_continuous a b w a hw).add (shiftedSq_continuous a b w (-a) hw)).div_const 2
    exact hC.continuousOn.congr (fun s hs ↦ shiftedSq_eq a b w s hs hw)
  exact (continuousOn_const.mul (hc 0)).add (continuousOn_const.mul (hc b))

#print axioms contact_bayes_date_continuousOn

/-- Gaussian Bayes regret at a date for the two-point prior. -/
def contactDateValue (b w s : ℝ) : ℝ :=
  (1-w)*weightedSqDate 0 (gaussianOracle 0) (saddleForecast b w) s
    + w*weightedSqDate b (gaussianOracle b) (saddleForecast b w) s

theorem contactDateValue_le_terminal {b w s : ℝ} (hb : 0 ≤ b) (hw : w ∈ Ioo 0 1)
    (hs : 0 < s) :
    contactDateValue b w s ≤ gaussianTerminalValue := by
  unfold gaussianTerminalValue
  apply le_csInf
  · exact ⟨_,⟨(fun _ ↦ 0),⟨measurable_const,fun _ ↦ by norm_num⟩,rfl⟩⟩
  · rintro _ ⟨d,hd,rfl⟩
    let O := gaussianOracle
    let D := saddleForecast b w
    let f : Forecast := fun _ ↦ d
    have hf : ForecastAdmissible f := ⟨hd.1.comp measurable_snd,fun _ ↦ hd.2⟩
    have hD : ForecastAdmissible D := ⟨(continuous_saddleForecast b w hw).measurable,
      fun s z ↦ saddleForecast_bounded b w s z hw⟩
    have r1 a := weightedSq_row a s hs.le (f := O a) (oracle_measurable a) hD.1
      (gaussianOracle_bounded a) hD.2
    have r2 a := weightedSq_row a s hs.le (f := O a) (oracle_measurable a) hf.1
      (gaussianOracle_bounded a) hf.2
    have hi : contactDateValue b w s ≤ (1-w)*gaussianRiskDate s 0 d + w*gaussianRiskDate s b d := by
      unfold contactDateValue weightedSqDate gaussianRiskDate
      rw [←integral_const_mul,←integral_const_mul,←integral_const_mul,←integral_const_mul,
        ←integral_add ((r1 0).const_mul _) ((r1 b).const_mul _),
        ←integral_add ((r2 0).const_mul _) ((r2 b).const_mul _)]
      apply integral_mono ((r1 0).const_mul (1-w) |>.add ((r1 b).const_mul w))
        ((r2 0).const_mul (1-w) |>.add ((r2 b).const_mul w))
      intro z
      let u := (1-w)*gaussianMarginal 0 s z
      let v := w*gaussianMarginal b s z
      have hp : 0 < u+v := add_pos (mul_pos (sub_pos.mpr hw.2) (gaussianMarginal_pos ..))
        (mul_pos hw.1 (gaussianMarginal_pos ..))
      have h1 := weighted_square_decomposition u v (O 0 s z) (O b s z) (d z) hp.ne'
      have h2 := weighted_square_decomposition u v (O 0 s z) (O b s z) (D s z) hp.ne'
      dsimp [u,v,O,D] at h1 h2
      rw [exact_saddle_mean b w s z hw] at h1 h2
      simp only [sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, add_zero] at h2
      have hp' := mul_nonneg hp.le (sq_nonneg (D s z-d z))
      dsimp [u,v,D] at hp'
      dsimp [Pi.add_def]
      linarith only [h1,h2,hp']
    have H (a : ℝ) (ha : 0 ≤ a) :
        gaussianRiskDate s a d ≤ sSup ((fun a ↦ gaussianTerminalRisk a d) '' Ici 0) := by
      rw [←gaussianRiskDate_image_eq_terminal hs d]
      apply le_csSup
      · refine ⟨1,?_⟩
        rintro _ ⟨x,_,rfl⟩
        unfold gaussianRiskDate
        rw [←gaussianMarginal_integral x s hs.le]
        apply integral_mono (r2 x) (gaussianMarginal_integrable x s hs.le)
        intro z
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (square_sub_le_one_of_half (hd.2 z) (gaussianOracle_bounded x s z))
          (gaussianMarginal_pos x s z).le
      · exact mem_image_of_mem _ (mem_Ici.mpr ha)
    have He := add_le_add (mul_le_mul_of_nonneg_left (H 0 le_rfl) (sub_nonneg.mpr hw.2.le))
      (mul_le_mul_of_nonneg_left (H b hb) hw.1.le)
    linarith

theorem strict_terminal_value_of_contact_values {b w V : ℝ}
    (hb : 0 < b) (hw : w ∈ Ioo 0 1) (hV : 0 < V)
    (h0 : J 0 b w = V) (h1 : J b b w = V) :
    V < gaussianTerminalValue := by
  let F := contactDateValue b w
  have hFI : IntervalIntegrable F volume (0:ℝ) 1 := by
    have hh := (continuous_saddleForecast b w hw).measurable
    have hB := fun s z ↦ saddleForecast_bounded b w s z hw
    have i (a : ℝ) := weightedSq_date a (f := gaussianOracle a) (g := saddleForecast b w)
      (oracle_measurable a) hh (gaussianOracle_bounded a) hB
    exact ((i 0).const_mul (1-w)).add ((i b).const_mul w)
  have hv : (∫ s in (0:ℝ)..1, F s) = V := by
    unfold F contactDateValue
    simp only [weightedSqDate] at *
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    change (1-w)*J 0 b w + w*J b b w = V
    rw [h0,h1]
    ring
    all_goals
      apply IntervalIntegrable.const_mul
      exact weightedSq_date _ (f := gaussianOracle _) (g := saddleForecast b w)
        (oracle_measurable _) (continuous_saddleForecast b w hw).measurable
        (gaussianOracle_bounded _) (fun s z ↦ saddleForecast_bounded b w s z hw)
  have hUpper : ∀ s ∈ Ioc (0:ℝ) 1, F s ≤ gaussianTerminalValue :=
    fun s hs ↦ contactDateValue_le_terminal hb.le hw hs.1
  have hUpperAE : F ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] fun _ ↦ gaussianTerminalValue := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] using hUpper
  have hI : IntervalIntegrable (fun s ↦ gaussianTerminalValue-F s) volume (0:ℝ) 1 :=
    IntervalIntegrable.sub intervalIntegrable_const hFI
  have hM : 0 ≤ gaussianTerminalValue-V := by
    rw [←hv,←show (∫ _s in (0:ℝ)..1, gaussianTerminalValue) = gaussianTerminalValue by simp,
       ←intervalIntegral.integral_sub intervalIntegrable_const hFI]
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_nonneg_of_ae (hUpperAE.mono (fun _ h ↦ sub_nonneg.mpr h))
  by_contra! hv'
  have hzero : (∫ s in (0:ℝ)..1, (gaussianTerminalValue-F s)) = 0 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hFI,hv]
    simp only [intervalIntegral.integral_const,sub_zero,one_smul]
    linarith
  have he : F =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] (fun _ ↦ gaussianTerminalValue) := by
    have hZ := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
      (hUpperAE.mono (fun _ h ↦ sub_nonneg.mpr h)) hI).1 hzero
    exact hZ.mono fun s hz ↦ (sub_eq_zero.mp hz).symm
  have hcont : ContinuousOn F (Ici 0) := contact_bayes_date_continuousOn b w hw
  have hb' : Ioc (0:ℝ) 1 ⊆ closure (interior (Ioc (0:ℝ) 1)) := by
    rw [interior_Ioc,closure_Ioo zero_ne_one]
    exact Ioc_subset_Icc_self
  have he' := Measure.eqOn_of_ae_eq he (hcont.mono (fun s hs ↦ hs.1.le))
    (continuousOn_const (c := gaussianTerminalValue)) hb'
  have hc0 : F 0 = gaussianTerminalValue := by
    have hC : ContinuousOn F (closure (Ioo (0:ℝ) 1)) := by
      rw [closure_Ioo zero_ne_one]
      exact hcont.mono (fun s hs ↦ hs.1)
    have heC := (he'.mono Ioo_subset_Ioc_self).of_subset_closure hC continuousOn_const
      subset_closure Subset.rfl
    exact heC (by rw [closure_Ioo zero_ne_one]; norm_num)
  have hF0 : F 0 = 0 := by
    simp [F,contactDateValue,weightedSqDate,saddleForecast,gaussianOracle]
  linarith

#print axioms contactDateValue_le_terminal
#print axioms strict_terminal_value_of_contact_values

end
end MathProofs.SequentialRobustLearning
