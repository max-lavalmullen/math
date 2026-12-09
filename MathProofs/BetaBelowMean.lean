import MathProofs.BetaMeanCDF

/-! The exact shifted beta comparison at every positive threshold below the mean. -/
namespace BetaTails
open Set MeasureTheory
noncomputable section

theorem mean_left_affine_tail_image {A u : ℝ} (hA : 0 < A) :
    (fun v : ℝ => referenceMean A*(1-v)) '' Ioo u 1 =
      Ioo 0 (referenceMean A*(1-u)) := by
  let m := referenceMean A
  have hm : 0 < m := (referenceMean_mem hA).1
  change (fun v : ℝ => m*(1-v)) '' Ioo u 1 = Ioo 0 (m*(1-u))
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨mul_pos hm (sub_pos.mpr hv.2), mul_lt_mul_of_pos_left (by linarith [hv.1]) hm⟩
  · intro hx
    refine ⟨1-x/m,⟨?_, sub_lt_self _ (div_pos hx.1 hm)⟩,?_⟩
    · have h : x/m < 1-u := (div_lt_iff₀ hm).2 (by simpa only [mul_comm (1-u) m] using hx.2)
      linarith
    · change m * (1-(1-x/m)) = x
      rw [sub_sub_cancel,mul_comm,div_mul_cancel₀ _ hm.ne']

theorem leftLevel_tail_image {A u : ℝ} (hA : 0 < A) (hu : u ∈ Ioo 0 1) :
    leftLevel A '' Ioo u 1 = Ioi (leftLevel A u) := by
  have hpos : leftLevel A u ∈ Ioi (0:ℝ) := by
    rw [← leftLevel_image hA]
    exact ⟨u,hu,rfl⟩
  have hmono := leftLevel_strictMono hA
  ext s
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact hmono ⟨hu.1.le,hu.2⟩ ⟨(hu.1.trans hv.1).le,hv.2⟩ hv.1
  · intro hs
    have ⟨hv,hv'⟩ := leftAtLevel_spec hA (hpos.trans hs)
    refine ⟨leftAtLevel A s,⟨?_,hv.2⟩,hv'⟩
    by_contra! h
    have H := hmono.monotoneOn ⟨hv.1.le,hv.2⟩ ⟨hu.1.le,hu.2⟩ h
    exact (not_le_of_gt hs) (hv' ▸ H)

theorem left_shifted_threshold_mass {A κ δ u : ℝ} (hA : 0 < A) (hu : u ∈ Ioo 0 1) :
    (∫ x in Ioo (0 : ℝ) (referenceMean A*(1-u)), betaKernel κ (A*κ+δ) x) =
      Real.exp (κ*betaLogPotential A (referenceMean A)) *
        ∫ s in Ioi (leftLevel A u), leftMeanBranchDensity A κ δ s := by
  rw [← mean_left_affine_tail_image hA,← leftLevel_tail_image hA hu,← integral_const_mul]
  have hsub : Ioo u 1 ⊆ Ioo 0 1 := fun _ hv => ⟨hu.1.trans hv.1,hv.2⟩
  have hi : InjOn (fun v : ℝ => referenceMean A*(1-v)) (Ioo u 1) := by
    intro v _ w _ h
    exact sub_right_injective (mul_left_cancel₀ (referenceMean_mem hA).1.ne' h)
  have hl := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun v _ => (left_affine_deriv A v).hasDerivWithinAt) hi (betaKernel κ (A*κ+δ))
  have hr := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
    (fun v hv => (hasDerivAt_leftLevel hA (hsub hv).1.le (hsub hv).2).hasDerivWithinAt)
    ((leftLevel_strictMono hA).monotoneOn.mono
      (fun _ hv => ⟨(hsub hv).1.le,(hsub hv).2⟩))
    (fun s => Real.exp (κ*betaLogPotential A (referenceMean A)) * leftMeanBranchDensity A κ δ s)
  rw [hl,hr]
  simp only [abs_neg,abs_of_pos (referenceMean_mem hA).1,smul_eq_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  dsimp only
  rw [left_mean_branch_jacobian hA (hsub hv)]
  ring

theorem left_threshold_level_fraction_strict {A k₁ k₂ δ z : ℝ} (hA : 0 < A)
    (hδ : 0 ≤ δ) (hk₁ : 0 < k₁) (hk : k₁ < k₂) (hz : 0 < z) :
    (∫ s in Ioi z, leftMeanBranchDensity A k₂ δ s) /
       (∫ s in Ioi (0 : ℝ), leftMeanBranchDensity A k₂ δ s) <
    (∫ s in Ioi z, leftMeanBranchDensity A k₁ δ s) /
       (∫ s in Ioi (0 : ℝ), leftMeanBranchDensity A k₁ δ s) := by
  let w := leftMeanBranchDensity A k₁ δ
  let f := (Ioi z).indicator (fun _ : ℝ => (1:ℝ))
  have hβ := add_pos_of_pos_of_nonneg (mul_pos hA hk₁) hδ
  have hw : Integrable w levelVolume := left_mean_branch_integrable hA hk₁ hβ
  have hp (s : ℝ) (hs : s ∈ Ioi 0) : 0 < w s := leftBranch_pos hA hs
  have hn (s : ℝ) (hs : s ∈ Ioi 0) : 0 ≤ w s := (hp s hs).le
  let ν : FiniteMeasure ℝ := ⟨levelDensityMeasure w, levelDensity_finite hw hn⟩
  have hA' : 0 < (ν : Measure ℝ) (Ioo 0 z) :=
    levelDensity_pos_interval hw.aemeasurable hp le_rfl hz
  have hB' : 0 < (ν : Measure ℝ) (Ioo z (z+1)) :=
    levelDensity_pos_interval hw.aemeasurable hp hz.le (by linarith)
  have hne : ν ≠ 0 := by
    intro h
    simp [h] at hA'
  have hfi : Integrable f (ν : Measure ℝ) :=
    (integrable_const (1:ℝ)).indicator measurableSet_Ioi
  have hmono : MonotoneOn f (Ici 0) := by
    intro x _ y _ hxy
    by_cases hx : x ∈ Ioi z
    · have hy : y ∈ Ioi z := (show z < x from hx).trans_le hxy
      simp [f,Set.indicator_of_mem,hx,hy]
    · by_cases hy : y ∈ Ioi z <;> simp [f,Set.indicator_of_notMem,Set.indicator_of_mem,hx,hy]
  have hsep (x : ℝ) (hx : x ∈ Ioo (0:ℝ) z) (y : ℝ) (hy : y ∈ Ioo z (z+1)) :
      x < y ∧ f x < f y := by
    refine ⟨hx.2.trans hy.1,?_⟩
    have hx' : x ∉ Ioi z := not_lt_of_ge hx.2.le
    have hy' : y ∈ Ioi z := hy.1
    simp [f,Set.indicator_of_notMem,Set.indicator_of_mem,hx',hy']
  have H := finite_positive_level_tilt ν hne hfi (sub_pos.mpr hk)
    (levelDensity_ae_nonneg w) hmono hA' hB' hsep
  have hI (g : ℝ → ℝ) : (∫ s, g s ∂(ν : Measure ℝ)) =
      ∫ s, w s * g s ∂levelVolume := levelDensity_integral hw.aemeasurable hn g
  have hmass : (ν.mass : ℝ) = ∫ s, w s ∂levelVolume := by
    have h := hI (fun _ => (1:ℝ))
    simpa [integral_const,measureReal_def,← FiniteMeasure.ennreal_mass] using h
  rw [hI,hI,hI,hmass] at H
  have hr (g : ℝ → ℝ) :
      (∫ s, (Ioi z).indicator g s ∂levelVolume) = ∫ s in Ioi z, g s := by
    rw [integral_indicator measurableSet_Ioi,levelVolume,
      Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_left.mpr (show Ioi z ⊆ Ioi (0:ℝ) from fun _ hs => hz.trans hs)]
  have hn₁ : (∫ s, w s * f s ∂levelVolume) = ∫ s in Ioi z, w s := by
    rw [← hr]
    congr 1
    funext s
    by_cases hs : s ∈ Ioi z <;> simp [f,hs]
  have hn₂ : (∫ s, w s * (f s * Real.exp (-(k₂-k₁)*s)) ∂levelVolume) =
      ∫ s in Ioi z, leftMeanBranchDensity A k₂ δ s := by
    rw [← hr]
    congr 1
    funext s
    by_cases hs : s ∈ Ioi z <;> simp [f,hs,leftBranch_exponential_tilt A k₁ k₂ δ s,w]
  have hd : (∫ s, w s * Real.exp (-(k₂-k₁)*s) ∂levelVolume) =
      ∫ s in Ioi (0 : ℝ), leftMeanBranchDensity A k₂ δ s := by
    unfold levelVolume
    simp only [leftBranch_exponential_tilt A k₁ k₂ δ,w]
  rwa [hn₁,hn₂,hd] at H


theorem shifted_mean_cdf_weak {A k₁ k₂ δ : ℝ} (hA : 1 ≤ A)
    (hδ : 0 ≤ δ) (hk₁ : 0 < k₁) (hk : k₁ < k₂) :
    betaCDF k₂ (A*k₂+δ) (referenceMean A) ≤ betaCDF k₁ (A*k₁+δ) (referenceMean A) := by
  by_cases h : 1 < A ∨ 0 < δ
  · exact (shifted_mean_cdf_strict hA hδ hk₁ hk h).le
  push_neg at h
  have heA := le_antisymm h.1 hA
  have heδ := le_antisymm h.2 hδ
  subst A
  subst δ
  have aux (k : ℝ) (hk' : 0 < k) : betaCDF k (1*k+0) (referenceMean 1) = 1/2 := by
    rw [shifted_mean_cdf_as_level_fraction zero_lt_one hk' (by simpa using hk')]
    have he : (∫ s in Ioi (0 : ℝ), leftMeanBranchDensity 1 k 0 s) =
        (∫ s in Ioi (0 : ℝ), rightMeanBranchDensity 1 k 0 s) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      rw [branch_odds_identity zero_lt_one hs]
      have H := matched_ratio_symmetric (leftAtLevel_spec zero_lt_one hs).1
        (rightAtLevel_spec zero_lt_one hs).1
        ((leftAtLevel_spec zero_lt_one hs).2.trans (rightAtLevel_spec zero_lt_one hs).2.symm)
      unfold meanOddsWeight
      simp [H]
    rw [he]
    have hp := level_integral_pos (right_mean_branch_integrable (A := 1) (δ := 0)
      zero_lt_one hk' (by simpa using hk')) (fun _ hs => rightBranch_pos zero_lt_one hs)
    field_simp [hp.ne']
    <;> ring
  rw [aux k₁ hk₁,aux k₂ (hk₁.trans hk)]

theorem shifted_threshold_cdf_factor {A κ δ u : ℝ} (hA : 0 < A)
    (hκ : 0 < κ) (hβ : 0 < A*κ+δ) (hu : u ∈ Ioo 0 1) :
    betaCDF κ (A*κ+δ) (referenceMean A*(1-u)) =
      ((∫ s in Ioi (leftLevel A u), leftMeanBranchDensity A κ δ s) /
        (∫ s in Ioi (0 : ℝ), leftMeanBranchDensity A κ δ s)) *
      betaCDF κ (A*κ+δ) (referenceMean A) := by
  have hx := (left_affine_coordinate_mem hA hu).1
  have hm := (referenceMean_mem hA).1
  have hp := level_integral_pos (left_mean_branch_integrable hA hκ hβ)
    (fun _ hs => leftBranch_pos hA hs)
  have hL : (∫ x in (0:ℝ)..referenceMean A, betaKernel κ (A*κ+δ) x) =
      Real.exp (κ*betaLogPotential A (referenceMean A)) *
        ∫ s in Ioi (0:ℝ), leftMeanBranchDensity A κ δ s := by
    rw [intervalIntegral.integral_of_le hm.le,integral_Ioc_eq_integral_Ioo]
    exact left_shifted_mean_mass hA
  have hZ : (∫ x in (0:ℝ)..(referenceMean A*(1-u)), betaKernel κ (A*κ+δ) x) =
      Real.exp (κ*betaLogPotential A (referenceMean A)) *
        ∫ s in Ioi (leftLevel A u), leftMeanBranchDensity A κ δ s := by
    rw [intervalIntegral.integral_of_le hx.le,integral_Ioc_eq_integral_Ioo]
    exact left_shifted_threshold_mass hA hu
  unfold betaCDF
  rw [hL,hZ]
  rw [div_mul_div_comm]
  rw [show (∫ s in Ioi (leftLevel A u), leftMeanBranchDensity A κ δ s) *
      (Real.exp (κ*betaLogPotential A (referenceMean A)) *
      (∫ s in Ioi (0:ℝ), leftMeanBranchDensity A κ δ s)) =
      (∫ s in Ioi (0:ℝ), leftMeanBranchDensity A κ δ s) *
      (Real.exp (κ*betaLogPotential A (referenceMean A)) *
      (∫ s in Ioi (leftLevel A u), leftMeanBranchDensity A κ δ s)) by ring]
  exact (mul_div_mul_left _ _ hp.ne').symm

theorem shifted_below_mean_cdf_strict {A k₁ k₂ δ x : ℝ} (hA : 1 ≤ A)
    (hδ : 0 ≤ δ) (hk₁ : 0 < k₁) (hk : k₁ < k₂) (hx : 0 < x)
    (hxm : x < referenceMean A) :
    betaCDF k₂ (A*k₂+δ) x < betaCDF k₁ (A*k₁+δ) x := by
  have hA₀ := zero_lt_one.trans_le hA
  let m := referenceMean A
  have hm := (referenceMean_mem hA₀).1
  let u := 1-x/m
  have hu : u ∈ Ioo 0 1 :=
    ⟨sub_pos.mpr ((div_lt_iff₀ hm).2 (by simpa using hxm)),sub_lt_self _ (div_pos hx hm)⟩
  have he : referenceMean A*(1-u) = x := by
    change m*(1-(1-x/m)) = x
    rw [sub_sub_cancel,mul_comm,div_mul_cancel₀ _ hm.ne']
  have hz : leftLevel A u ∈ Ioi (0:ℝ) := by
    rw [← leftLevel_image hA₀]
    exact ⟨u,hu,rfl⟩
  have hk₂ := hk₁.trans hk
  have hβ₁ := add_pos_of_pos_of_nonneg (mul_pos hA₀ hk₁) hδ
  have hβ₂ := add_pos_of_pos_of_nonneg (mul_pos hA₀ hk₂) hδ
  rw [← he, shifted_threshold_cdf_factor hA₀ hk₁ hβ₁ hu,
    shifted_threshold_cdf_factor hA₀ hk₂ hβ₂ hu]
  have hmean := shifted_mean_cdf_weak hA hδ hk₁ hk
  have hfrac := left_threshold_level_fraction_strict hA₀ hδ hk₁ hk hz
  have hL₁ := level_integral_pos (left_mean_branch_integrable hA₀ hk₁ hβ₁)
    (fun _ hs => leftBranch_pos hA₀ hs)
  have hL₂ := level_integral_pos (left_mean_branch_integrable hA₀ hk₂ hβ₂)
    (fun _ hs => leftBranch_pos hA₀ hs)
  have hR₂ := level_integral_pos (right_mean_branch_integrable hA₀ hk₂ hβ₂)
    (fun _ hs => rightBranch_pos hA₀ hs)
  have hcp : 0 < betaCDF k₂ (A*k₂+δ) (referenceMean A) := by
    rw [shifted_mean_cdf_as_level_fraction hA₀ hk₂ hβ₂]
    exact div_pos hL₂ (add_pos hL₂ hR₂)
  have hn : 0 ≤ ∫ s in Ioi (leftLevel A u), leftMeanBranchDensity A k₁ δ s :=
    setIntegral_nonneg measurableSet_Ioi (fun _ hs => (leftBranch_pos hA₀ (hz.trans hs)).le)
  exact (mul_lt_mul_of_pos_right hfrac hcp).trans_le
    (mul_le_mul_of_nonneg_left hmean (div_nonneg hn hL₁.le))

theorem original_shifted_beta_below_mean_strict {a b δ k₁ k₂ x : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hδ : 0 ≤ δ) (hk₁ : 0 < k₁) (hk : k₁ < k₂)
    (hx : 0 < x) (hxm : x < mean a b) :
    betaCDF (k₂*a) (k₂*b+δ) x < betaCDF (k₁*a) (k₁*b+δ) x := by
  have hA : 1 ≤ b/a := (le_div_iff₀ ha).2 (by simpa using hab)
  have hm := referenceMean_eq_mean ha (ha.trans_le hab)
  have H := shifted_below_mean_cdf_strict hA hδ (mul_pos hk₁ ha)
    (mul_lt_mul_of_pos_right hk ha) hx (hm.symm ▸ hxm)
  have he (k : ℝ) : b/a*(k*a) = k*b := by field_simp [ha.ne']; ring
  simpa only [he] using H

#print axioms shifted_mean_cdf_weak
#print axioms shifted_threshold_cdf_factor
#print axioms original_shifted_beta_below_mean_strict

#print axioms left_shifted_threshold_mass
#print axioms left_threshold_level_fraction_strict
end
end BetaTails
