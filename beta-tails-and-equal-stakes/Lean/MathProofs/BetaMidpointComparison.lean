import MathProofs.BetaMidpointTransform
import MathProofs.BetaFiniteLikelihood
import MathProofs.BetaMeanCDF

/-! The strict comparison at the actual beta midpoint under increasing concentration. -/
namespace BetaTails
open Set MeasureTheory
noncomputable section

def midpointWeight (s d k y : ℝ) := Real.exp (-(k*s)*softplusCentered (y/k)+d*y)

theorem half_le_softplusCentered (z : ℝ) : z/2 ≤ softplusCentered z := by
  have h := Real.log_le_log (Real.exp_pos z) (show Real.exp z ≤ 1+Real.exp z by linarith)
  rw [Real.log_exp] at h
  unfold softplusCentered
  linarith

theorem midpointWeight_integrable {s d k : ℝ} (hs : 0 < s) (hk : 0 < k) (hd : d < s/2) :
    Integrable (midpointWeight s d k) levelVolume := by
  have H := integrableOn_exp_mul_Ioi (show d-s/2 < 0 by linarith) 0
  apply H.mono' (by unfold midpointWeight softplusCentered; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
  unfold midpointWeight
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have he := mul_le_mul_of_nonneg_left (half_le_softplusCentered (y/k)) (mul_pos hk hs).le
  have hp : k*s*(y/k/2) = s*y/2 := by field_simp [hk.ne']; ring
  rw [hp] at he
  linarith only [he]

theorem rescaled_midpoint_odds_strict {s d k₁ k₂ : ℝ} (hs : 0 < s)
    (hd : 0 < d) (hds : d < s/2) (hk₁ : 0 < k₁) (hk : k₁ < k₂) :
    (∫ y in Ioi (0:ℝ), midpointWeight s (-d) k₂ y) /
        (∫ y in Ioi (0:ℝ), midpointWeight s d k₂ y) <
    (∫ y in Ioi (0:ℝ), midpointWeight s (-d) k₁ y) /
        (∫ y in Ioi (0:ℝ), midpointWeight s d k₁ y) := by
  let w := midpointWeight s d k₁
  let f := fun y => Real.exp (s*(k₁*softplusCentered (y/k₁)-k₂*softplusCentered (y/k₂)))
  let g := fun y => Real.exp (-(2*d)*y)
  have hk₂ := hk₁.trans hk
  have hnD : -d < s/2 := by linarith
  have hw : Integrable w levelVolume := midpointWeight_integrable hs hk₁ hds
  have hn (y : ℝ) (_ : y ∈ Ioi 0) : 0 ≤ w y := (Real.exp_pos _).le
  have hp (y : ℝ) (_ : y ∈ Ioi 0) : 0 < w y := Real.exp_pos _
  have hF (y : ℝ) : w y*f y = midpointWeight s d k₂ y := by
    unfold w f midpointWeight
    rw [← Real.exp_add]
    congr 1
    ring
  have hG (y : ℝ) : w y*g y = midpointWeight s (-d) k₁ y := by
    unfold w g midpointWeight
    rw [← Real.exp_add]
    congr 1
    ring
  have hFG (y : ℝ) : w y*(f y*g y) = midpointWeight s (-d) k₂ y := by
    rw [← mul_assoc,hF]
    unfold g midpointWeight
    rw [← Real.exp_add]
    congr 1
    ring
  let ν : FiniteMeasure ℝ := ⟨levelDensityMeasure w,levelDensity_finite hw hn⟩
  have hA : 0 < (ν : Measure ℝ) (Ioo 1 2) :=
    levelDensity_pos_interval hw.aemeasurable hp (by norm_num) (by norm_num)
  have hB : 0 < (ν : Measure ℝ) (Ioo 3 4) :=
    levelDensity_pos_interval hw.aemeasurable hp (by norm_num) (by norm_num)
  have hν : ν ≠ 0 := by intro h; simp [h] at hA
  have hi (u : ℝ → ℝ) : (∫ y, u y ∂(ν : Measure ℝ)) =
      ∫ y, w y*u y ∂levelVolume := levelDensity_integral hw.aemeasurable hn u
  have hfi : Integrable f (ν : Measure ℝ) :=
    (levelDensity_integrable_iff hw.aemeasurable hn).2
      ((midpointWeight_integrable hs hk₂ hds).congr (ae_of_all _ (fun y => (hF y).symm)))
  have hgi : Integrable g (ν : Measure ℝ) :=
    (levelDensity_integrable_iff hw.aemeasurable hn).2
      ((midpointWeight_integrable hs hk₁ hnD).congr (ae_of_all _ (fun y => (hG y).symm)))
  have hfgi : Integrable (fun y => f y*g y) (ν : Measure ℝ) :=
    (levelDensity_integrable_iff hw.aemeasurable hn).2
      ((midpointWeight_integrable hs hk₂ hnD).congr (ae_of_all _ (fun y => (hFG y).symm)))
  have hden : 0 < ∫ y, f y ∂(ν : Measure ℝ) := by
    rw [hi]
    simp only [hF]
    exact level_integral_pos (midpointWeight_integrable hs hk₂ hds) (fun _ _ => Real.exp_pos _)
  have hsm : StrictMonoOn f (Ici 0) := by
    intro x hx y hy hxy
    exact Real.exp_lt_exp.mpr (rescaled_midpoint_log_ratio_strict hs hk₁ hk hx hy hxy)
  have hsg : StrictAnti g := by
    intro x y hxy
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy (by linarith))
  have hpsep (x : ℝ) (hx : x ∈ Ioo (1:ℝ) 2) (y : ℝ) (hy : y ∈ Ioo (3:ℝ) 4) :
      f x < f y ∧ g y < g x := by
    have hxy := hx.2.trans ((by norm_num : (2:ℝ)<3).trans hy.1)
    exact ⟨hsm (zero_le_one.trans hx.1.le) ((by norm_num : (0:ℝ)≤3).trans hy.1.le) hxy,hsg hxy⟩
  have H := finite_level_likelihood_decrease ν hν hfi hgi hfgi hden
    (levelDensity_ae_nonneg w) hsm.monotoneOn (hsg.antitone.antitoneOn _) hA hB hpsep
  have hmass : (ν.mass : ℝ) = ∫ y, w y ∂levelVolume := by
    have h := hi (fun _ => (1:ℝ))
    simpa [integral_const,measureReal_def,← FiniteMeasure.ennreal_mass] using h
  rw [hi,hi,hi,hmass] at H
  simpa only [hF,hG,hFG,w,levelVolume] using H

theorem rescaled_midpoint_mass {s d k : ℝ} (hk : 0 < k) :
    (∫ z in Ioi (0:ℝ), Real.exp (-(k*s)*softplusCentered z+(k*d)*z)) =
      k⁻¹ * ∫ y in Ioi (0:ℝ), midpointWeight s d k y := by
  have H := integral_comp_mul_left_Ioi (midpointWeight s d k) 0 hk
  simp only [mul_zero,smul_eq_mul] at H
  rw [← H]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z _
  unfold midpointWeight
  dsimp only
  rw [mul_div_cancel_left₀ _ hk.ne']
  congr 1
  ring

theorem beta_midpoint_fraction {a b k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    fixedMeanCDF a b (1/2) k =
      let L := ∫ y in Ioi (0:ℝ), midpointWeight (a+b) (-(a-b)/2) k y
      let R := ∫ y in Ioi (0:ℝ), midpointWeight (a+b) ((a-b)/2) k y
      L/(L+R) := by
  have hI := betaKernel_integrable (mul_pos hk ha) (mul_pos hk hb)
  have hL : IntervalIntegrable (betaKernel (k*a) (k*b)) volume 0 (1/2) := by
    apply hI.mono_set
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1/2),uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right (by norm_num)
  have hR : IntervalIntegrable (betaKernel (k*a) (k*b)) volume (1/2) 1 := by
    apply hI.mono_set
    rw [uIcc_of_le (by norm_num : (1/2:ℝ)≤1),uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left (by norm_num)
  unfold fixedMeanCDF betaCDF
  rw [← intervalIntegral.integral_add_adjacent_intervals hL hR,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/2),
    intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ)≤1),
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo,
    midpoint_left_mass,midpoint_right_mass]
  simp only [show (k*(a-b)/2) = k*((a-b)/2) by ring,
    show (fun z : ℝ => Real.exp (-(k*(a+b))*softplusCentered z-k*((a-b)/2)*z)) =
      (fun z : ℝ => Real.exp (-(k*(a+b))*softplusCentered z+(k*(-(a-b)/2))*z)) by
        funext z; congr 1; ring,
    rescaled_midpoint_mass hk]
  rw [← mul_add,mul_div_mul_left _ _ (inv_ne_zero hk.ne')]

theorem original_beta_at_half_strict {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    StrictAntiOn (fixedMeanCDF a b (1/2)) (Ioi 0) := by
  intro k₁ hk₁ k₂ hk₂ hk
  have ha := hb.trans hba
  have hs := add_pos ha hb
  have hd : 0 < (a-b)/2 := by linarith
  have hds : (a-b)/2 < (a+b)/2 := by linarith
  have hL (k : ℝ) (h : 0 < k) :
      0 < ∫ y in Ioi (0:ℝ), midpointWeight (a+b) (-(a-b)/2) k y :=
    level_integral_pos (midpointWeight_integrable hs h (by linarith)) (fun _ _ => Real.exp_pos _)
  have hR (k : ℝ) (h : 0 < k) :
      0 < ∫ y in Ioi (0:ℝ), midpointWeight (a+b) ((a-b)/2) k y :=
    level_integral_pos (midpointWeight_integrable hs h hds) (fun _ _ => Real.exp_pos _)
  have H := rescaled_midpoint_odds_strict hs hd hds hk₁ hk
  rw [div_lt_div_iff₀ (hR k₂ hk₂) (hR k₁ hk₁)] at H
  rw [beta_midpoint_fraction ha hb hk₁,beta_midpoint_fraction ha hb hk₂,
    div_lt_div_iff₀ (add_pos (hL k₂ hk₂) (hR k₂ hk₂)) (add_pos (hL k₁ hk₁) (hR k₁ hk₁))]
  simpa only [neg_div] using (by linarith only [H] :
    (∫ y in Ioi (0:ℝ), midpointWeight (a+b) (-((a-b)/2)) k₂ y) *
      ((∫ y in Ioi (0:ℝ), midpointWeight (a+b) (-((a-b)/2)) k₁ y) +
       (∫ y in Ioi (0:ℝ), midpointWeight (a+b) ((a-b)/2) k₁ y)) <
    (∫ y in Ioi (0:ℝ), midpointWeight (a+b) (-((a-b)/2)) k₁ y) *
      ((∫ y in Ioi (0:ℝ), midpointWeight (a+b) (-((a-b)/2)) k₂ y) +
       (∫ y in Ioi (0:ℝ), midpointWeight (a+b) ((a-b)/2) k₂ y)))

#print axioms rescaled_midpoint_odds_strict
#print axioms beta_midpoint_fraction
#print axioms original_beta_at_half_strict
end
end BetaTails
