import MathProofs.BetaMidpointComparison
import MathProofs.BetaConditionalTail
import MathProofs.BetaExterior

/-! Strict monotonicity on the exterior of the mean–midpoint interval. -/
namespace BetaTails
open Set MeasureTheory
noncomputable section

def midpointEnergy (a b z : ℝ) :=
  (a+b)*softplusCentered z+((a-b)/2)*z

def midpointLeftRaw (a b k z : ℝ) :=
  Real.exp (-k*midpointEnergy a b z)

theorem midpoint_energy_strictMono {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    StrictMonoOn (midpointEnergy a b) (Ici 0) := by
  have ha := hb.trans hba
  intro x hx y hy hxy
  exact add_lt_add
    (mul_lt_mul_of_pos_left (softplusCentered_strictMonoOn hx hy hxy) (add_pos ha hb))
    (mul_lt_mul_of_pos_left hxy (show 0 < (a-b)/2 by linarith))

theorem midpoint_raw_integrable {a b k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    Integrable (midpointLeftRaw a b k) levelVolume := by
  have H := integrableOn_exp_mul_Ioi (neg_neg_of_pos (mul_pos hk ha)) 0
  apply H.mono' (by unfold midpointLeftRaw midpointEnergy softplusCentered; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
  unfold midpointLeftRaw
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (half_le_softplusCentered y) (add_pos ha hb).le
  have hh : a*y ≤ midpointEnergy a b y := by unfold midpointEnergy; linarith only [h]
  have hhh := mul_le_mul_of_nonpos_left hh (neg_nonpos.mpr hk.le)
  linarith only [hhh]

theorem left_logistic_tail_image {z₀ : ℝ} (hz₀ : 0 ≤ z₀) :
    (fun z : ℝ => 1-logistic z) '' Ioi z₀ = Ioo 0 (1-logistic z₀) := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨sub_pos.mpr (logistic_lt_one z),sub_lt_sub_left (logistic_strictMono hz) 1⟩
  · intro hx
    have h₀ : logistic z₀ < 1-x := by linarith [hx.2]
    have h : 1-x ∈ Ioo (0:ℝ) 1 := ⟨(logistic_pos z₀).trans h₀,by linarith [hx.1]⟩
    let z := Real.log ((1-x)/(1-(1-x)))
    have hz : logistic z = 1-x := logistic_at_logit h
    have hgt : z₀ < z := logistic_strictMono.lt_iff_lt.mp (hz.symm ▸ h₀)
    refine ⟨z,hgt,?_⟩
    change 1-logistic z = x
    rw [hz,sub_sub_cancel]

theorem midpoint_left_tail_mass {a b k z₀ : ℝ} (hz₀ : 0 ≤ z₀) :
    (∫ x in Ioo (0:ℝ) (1-logistic z₀), betaKernel (k*a) (k*b) x) =
      ∫ z in Ioi z₀, midpointLeftRaw a b k z := by
  rw [← left_logistic_tail_image hz₀]
  have hi : InjOn (fun z => 1-logistic z) (Ioi z₀) :=
    (sub_right_injective.comp logistic_strictMono.injective).injOn
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun z _ => (logistic_left_hasDerivAt z).hasDerivWithinAt) hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z _
  have hp := logistic_pos z
  have hq := logistic_lt_one z
  have hP : 0 < logistic z*(1-logistic z) := mul_pos hp (sub_pos.mpr hq)
  have hx : 1-logistic z ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hq,by linarith⟩
  dsimp only
  rw [smul_eq_mul,abs_neg,abs_of_pos hP,
    show logistic z*(1-logistic z) = (1-logistic z)*(1-(1-logistic z)) by ring,
    beta_kernel_times_logistic_jacobian hx,logistic_left_log_weight]
  unfold midpointLeftRaw midpointEnergy
  congr 1
  ring

theorem midpoint_left_tail_factor {a b k z₀ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hk : 0 < k) (hz₀ : 0 ≤ z₀) :
    fixedMeanCDF a b (1-logistic z₀) k =
      ((∫ z in Ioi z₀, midpointLeftRaw a b k z) /
       (∫ z in Ioi (0:ℝ), midpointLeftRaw a b k z)) *
       fixedMeanCDF a b (1/2) k := by
  have hL : (∫ x in (0:ℝ)..(1/2), betaKernel (k*a) (k*b) x) =
      ∫ z in Ioi (0:ℝ), midpointLeftRaw a b k z := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/2),integral_Ioc_eq_integral_Ioo]
    simpa only [show (1:ℝ)-logistic 0 = 1/2 by norm_num [logistic]]
      using (midpoint_left_tail_mass (a := a) (b := b) (k := k) (z₀ := 0) le_rfl)
  have hE : (∫ x in (0:ℝ)..(1-logistic z₀), betaKernel (k*a) (k*b) x) =
      ∫ z in Ioi z₀, midpointLeftRaw a b k z := by
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr (logistic_lt_one z₀).le),
      integral_Ioc_eq_integral_Ioo]
    exact midpoint_left_tail_mass hz₀
  unfold fixedMeanCDF betaCDF
  rw [hL,hE,div_mul_div_comm]
  have hp := level_integral_pos (midpoint_raw_integrable ha hb hk) (fun _ _ => Real.exp_pos _)
  rw [mul_comm (∫ z in Ioi z₀, midpointLeftRaw a b k z)]
  exact (mul_div_mul_left _ _ hp.ne').symm

theorem original_beta_below_half_strict {a b x : ℝ} (hb : 0 < b) (hba : b < a)
    (hx : 0 < x) (hxh : x < 1/2) :
    StrictAntiOn (fixedMeanCDF a b x) (Ioi 0) := by
  have ha := hb.trans hba
  have hxR : 1-x ∈ Ioo (1/2:ℝ) 1 := ⟨by linarith,by linarith⟩
  let z := Real.log ((1-x)/(1-(1-x)))
  have hz : 0 < z := midpoint_logit_positive hxR
  have he : 1-logistic z = x := by
    rw [show logistic z = 1-x from logistic_at_logit ⟨(by norm_num : (0:ℝ)<1/2).trans hxR.1,hxR.2⟩,
      sub_sub_cancel]
  intro k₁ hk₁ k₂ hk₂ h
  let v := fun y => Real.exp (-(k₂-k₁)*midpointEnergy a b y)
  have H := level_upper_tail_comparison (w := midpointLeftRaw a b k₁)
      (w₂ := midpointLeftRaw a b k₂) (v := v) hz
    (midpoint_raw_integrable ha hb hk₁) (midpoint_raw_integrable ha hb hk₂)
    (fun _ _ => Real.exp_pos _) (fun _ _ => Real.exp_pos _)
    (fun y _ => by unfold v midpointLeftRaw; rw [← Real.exp_add]; congr 1; ring)
    (fun _ hy₁ _ hy₂ hxy => Real.exp_lt_exp.mpr
      (mul_lt_mul_of_neg_left (midpoint_energy_strictMono hb hba hy₁ hy₂ hxy) (by linarith)))
  have hβ := original_beta_at_half_strict hb hba hk₁ hk₂ h
  have hp : 0 < fixedMeanCDF a b (1/2) k₂ := by
    rw [beta_midpoint_fraction ha hb hk₂]
    exact div_pos (level_integral_pos (midpointWeight_integrable (add_pos ha hb) hk₂ (by linarith))
      (fun _ _ => Real.exp_pos _))
      (add_pos (level_integral_pos (midpointWeight_integrable (add_pos ha hb) hk₂ (by linarith))
        (fun _ _ => Real.exp_pos _))
        (level_integral_pos (midpointWeight_integrable (add_pos ha hb) hk₂ (by linarith))
        (fun _ _ => Real.exp_pos _)))
  have hn : 0 ≤ (∫ y in Ioi z, midpointLeftRaw a b k₁ y) /
      (∫ y in Ioi (0:ℝ), midpointLeftRaw a b k₁ y) :=
    div_nonneg (setIntegral_nonneg measurableSet_Ioi (fun _ _ => (Real.exp_pos _).le))
      (level_integral_pos (midpoint_raw_integrable ha hb hk₁) (fun _ _ => Real.exp_pos _)).le
  rw [← he,midpoint_left_tail_factor ha hb hk₁ hz.le,midpoint_left_tail_factor ha hb hk₂ hz.le]
  exact (mul_lt_mul_of_pos_right H hp).trans_le (mul_le_mul_of_nonneg_left hβ.le hn)

theorem original_beta_left_exterior_all {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hxh : x ≤ min (mean a b) (1/2)) (he : ¬(mean a b=1/2 ∧ x=1/2)) :
    StrictAntiOn (fixedMeanCDF a b x) (Ioi 0) := by
  rcases le_or_gt a b with hab | hba
  · apply fixedMeanCDF_left_exterior ha hab hx ((le_min_iff.mp hxh).1)
    rintro ⟨h,hh⟩
    have hhm : mean a b = 1/2 := by unfold mean; rw [← h]; field_simp [ha.ne']; ring
    exact he ⟨hhm,hh.trans hhm⟩
  · rcases (le_min_iff.mp hxh).2.lt_or_eq with h | h
    · exact original_beta_below_half_strict hb hba hx h
    · rw [h]
      exact original_beta_at_half_strict hb hba

theorem original_beta_right_exterior_all {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x < 1) (hxh : max (mean a b) (1/2) ≤ x) (he : ¬(mean a b=1/2 ∧ x=1/2)) :
    StrictMonoOn (fixedMeanCDF a b x) (Ioi 0) := by
  have hL : 0 < 1-x := sub_pos.mpr hx
  have hR : 1-x ≤ min (mean b a) (1/2) := by
    have H := max_le_iff.mp hxh
    rw [mean_reflect ha hb]
    exact le_min (sub_le_sub_left H.1 1) (by linarith [H.2])
  have hE : ¬(mean b a = 1/2 ∧ 1-x=1/2) := by
    rintro ⟨h₁,h₂⟩
    rw [mean_reflect ha hb] at h₁
    exact he ⟨by linarith,by linarith⟩
  intro k₁ hk₁ k₂ hk₂ hk
  have H := original_beta_left_exterior_all hb ha hL hR hE hk₁ hk₂ hk
  have hx₀ : 0 ≤ x := (by norm_num : (0:ℝ)≤1/2).trans (max_le_iff.mp hxh).2
  have H₁ := betaCDF_reflection (mul_pos hk₁ ha) (mul_pos hk₁ hb) hx₀ hx.le
  have H₂ := betaCDF_reflection (mul_pos hk₂ ha) (mul_pos hk₂ hb) hx₀ hx.le
  unfold fixedMeanCDF at H ⊢
  linarith only [H,H₁,H₂]

#print axioms midpoint_left_tail_mass
#print axioms original_beta_below_half_strict
#print axioms original_beta_left_exterior_all
#print axioms original_beta_right_exterior_all
end
end BetaTails
