import MathProofs.BetaMeanOddsStrict

/-! The shifted mean CDF comparison in the original beta parameters. -/
namespace BetaTails
open MeasureTheory Set

noncomputable section

theorem level_integral_pos {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi (0 : ℝ)))
    (hp : ∀ s ∈ Ioi (0 : ℝ), 0 < f s) : 0 < ∫ s in Ioi (0 : ℝ), f s := by
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] f :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun z hz => (hp z hz).le)
  apply (integral_pos_iff_support_of_nonneg_ae hnon hf).2
  have hsub : Ioo (1:ℝ) 2 ⊆ Ioi 0 := fun _ hx => zero_lt_one.trans hx.1
  have hF : Ioo (1:ℝ) 2 ⊆ Function.support f := fun z hz => (hp z (hsub hz)).ne'
  have hpos : 0 < volume.restrict (Ioi 0) (Ioo (1:ℝ) 2) := by
    rw [Measure.restrict_apply measurableSet_Ioo,Set.inter_eq_left.mpr hsub,Real.volume_Ioo]
    norm_num
  exact hpos.trans_le (measure_mono hF)

theorem shifted_mean_cdf_as_level_fraction {A κ δ : ℝ} (hA : 0 < A)
    (hκ : 0 < κ) (hβ : 0 < A*κ+δ) :
    betaCDF κ (A*κ+δ) (referenceMean A) =
      (∫ s in Ioi (0 : ℝ), leftMeanBranchDensity A κ δ s) /
      ((∫ s in Ioi (0 : ℝ), leftMeanBranchDensity A κ δ s) +
       (∫ s in Ioi (0 : ℝ), rightMeanBranchDensity A κ δ s)) := by
  let m := referenceMean A
  let β := A*κ+δ
  have hm := referenceMean_mem hA
  have hfull := betaKernel_integrable hκ hβ
  have hL : IntervalIntegrable (betaKernel κ β) volume 0 m := by
    apply hfull.mono_set
    rw [uIcc_of_le hm.1.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hm.2.le
  have hR : IntervalIntegrable (betaKernel κ β) volume m 1 := by
    apply hfull.mono_set
    rw [uIcc_of_le hm.2.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left hm.1.le
  have hsum := intervalIntegral.integral_add_adjacent_intervals hL hR
  have hlmass : (∫ x in (0:ℝ)..m, betaKernel κ β x) =
      Real.exp (κ*betaLogPotential A m) * ∫ s in Ioi (0:ℝ), leftMeanBranchDensity A κ δ s := by
    rw [intervalIntegral.integral_of_le hm.1.le, integral_Ioc_eq_integral_Ioo]
    exact left_shifted_mean_mass hA
  have hrmass : (∫ x in m..(1:ℝ), betaKernel κ β x) =
      Real.exp (κ*betaLogPotential A m) * ∫ s in Ioi (0:ℝ), rightMeanBranchDensity A κ δ s := by
    rw [intervalIntegral.integral_of_le hm.2.le, integral_Ioc_eq_integral_Ioo]
    exact right_shifted_mean_mass hA
  change betaCDF κ β m = _
  unfold betaCDF
  rw [← hsum,hlmass,hrmass,← mul_add]
  rw [mul_div_mul_left _ _ (Real.exp_pos _).ne']

theorem shifted_mean_cdf_strict {A k₁ k₂ δ : ℝ} (hA : 1 ≤ A)
    (hδ : 0 ≤ δ) (hk₁ : 0 < k₁) (hk : k₁ < k₂) (hstrict : 1 < A ∨ 0 < δ) :
    betaCDF k₂ (A*k₂+δ) (referenceMean A) < betaCDF k₁ (A*k₁+δ) (referenceMean A) := by
  have hA₀ := zero_lt_one.trans_le hA
  have hk₂ := hk₁.trans hk
  have hβ₁ := add_pos_of_pos_of_nonneg (mul_pos hA₀ hk₁) hδ
  have hβ₂ := add_pos_of_pos_of_nonneg (mul_pos hA₀ hk₂) hδ
  have hL₁ := level_integral_pos (left_mean_branch_integrable hA₀ hk₁ hβ₁)
    (fun _ hs => leftBranch_pos hA₀ hs)
  have hL₂ := level_integral_pos (left_mean_branch_integrable hA₀ hk₂ hβ₂)
    (fun _ hs => leftBranch_pos hA₀ hs)
  have hR₁ := level_integral_pos (right_mean_branch_integrable hA₀ hk₁ hβ₁)
    (fun _ hs => rightBranch_pos hA₀ hs)
  have hR₂ := level_integral_pos (right_mean_branch_integrable hA₀ hk₂ hβ₂)
    (fun _ hs => rightBranch_pos hA₀ hs)
  rw [shifted_mean_cdf_as_level_fraction hA₀ hk₂ hβ₂,
    shifted_mean_cdf_as_level_fraction hA₀ hk₁ hβ₁,
    div_lt_div_iff₀ (add_pos hL₂ hR₂) (add_pos hL₁ hR₁)]
  have H := shifted_mean_level_odds_decrease hA hδ hk₁ hk hstrict
  rw [div_lt_div_iff₀ hR₂ hR₁] at H
  linarith only [H]

theorem original_shifted_beta_at_mean_strict {a b δ k₁ k₂ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hδ : 0 ≤ δ) (hk₁ : 0 < k₁) (hk : k₁ < k₂)
    (hstrict : a < b ∨ 0 < δ) :
    betaCDF (k₂*a) (k₂*b+δ) (mean a b) <
      betaCDF (k₁*a) (k₁*b+δ) (mean a b) := by
  have hA : 1 ≤ b/a := (le_div_iff₀ ha).2 (by simpa using hab)
  have hr : 1 < b/a ∨ 0 < δ := hstrict.imp
    (fun hab' => (lt_div_iff₀ ha).2 (by simpa using hab')) id
  have H := shifted_mean_cdf_strict hA hδ (mul_pos hk₁ ha) (mul_lt_mul_of_pos_right hk ha) hr
  rw [referenceMean_eq_mean ha (ha.trans_le hab)] at H
  have he (k : ℝ) : b/a*(k*a) = k*b := by field_simp [ha.ne']; ring
  simpa only [he] using H

#print axioms shifted_mean_cdf_as_level_fraction
#print axioms shifted_mean_cdf_strict
#print axioms original_shifted_beta_at_mean_strict
end
end BetaTails
