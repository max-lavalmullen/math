import MathProofs.BetaMeanIntegrability
import MathProofs.BetaDensityMeasure

/-! Strict monotonicity of the exact ratio of the two shifted mean masses. -/
namespace BetaTails
open MeasureTheory Set

noncomputable section

theorem rightBranch_pos {A κ δ s : ℝ} (hA : 0 < A) (hs : 0 < s) :
    0 < rightMeanBranchDensity A κ δ s := by
  have hv := (rightAtLevel_spec hA hs).1
  have hx := (right_affine_coordinate_mem hA hv).2
  exact div_pos (mul_pos (Real.exp_pos _)
    (Real.rpow_pos_of_pos (sub_pos.mpr hx) δ)) hv.1

theorem leftBranch_pos {A κ δ s : ℝ} (hA : 0 < A) (hs : 0 < s) :
    0 < leftMeanBranchDensity A κ δ s := by
  have hu := (leftAtLevel_spec hA hs).1
  have hx := (left_affine_coordinate_mem hA hu).2
  exact div_pos (mul_pos (Real.exp_pos _)
    (Real.rpow_pos_of_pos (sub_pos.mpr hx) δ)) hu.1

theorem odds_weight_pos {A δ s : ℝ} (hA : 0 < A) (hs : 0 < s) :
    0 < meanOddsWeight A δ s := by
  have hR : 0 < rightMeanBranchDensity A 1 δ s := rightBranch_pos hA hs
  have hL : 0 < leftMeanBranchDensity A 1 δ s := leftBranch_pos hA hs
  rw [branch_odds_identity hA hs] at hL
  exact pos_of_mul_pos_left hL hR.le

theorem meanOddsWeight_Ici {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 ≤ δ)
    (hstrict : 1 < A ∨ 0 < δ) : MonotoneOn (meanOddsWeight A δ) (Ici 0) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · rfl
  by_cases hs0 : 0 < s
  · exact (meanOddsWeight_strictMono hA hδ hstrict hs0 (hs0.trans hlt) hlt).le
  · have he : s = 0 := le_antisymm (le_of_not_gt hs0) hs
    subst s
    have hz : meanOddsWeight A δ 0 = 0 := by simp [meanOddsWeight,leftAtLevel,rightAtLevel]
    rw [hz]
    exact (odds_weight_pos (zero_lt_one.trans_le hA) hlt).le

theorem leftBranch_exponential_tilt (A k₁ k₂ δ s : ℝ) :
    leftMeanBranchDensity A k₂ δ s =
      leftMeanBranchDensity A k₁ δ s * Real.exp (-(k₂-k₁)*s) := by
  unfold leftMeanBranchDensity
  rw [show -k₂*s = -k₁*s+(-(k₂-k₁)*s) by ring, Real.exp_add]
  ring

theorem rightBranch_exponential_tilt (A k₁ k₂ δ s : ℝ) :
    rightMeanBranchDensity A k₂ δ s =
      rightMeanBranchDensity A k₁ δ s * Real.exp (-(k₂-k₁)*s) := by
  unfold rightMeanBranchDensity
  rw [show -k₂*s = -k₁*s+(-(k₂-k₁)*s) by ring, Real.exp_add]
  ring

theorem shifted_mean_level_odds_decrease {A k₁ k₂ δ : ℝ} (hA : 1 ≤ A)
    (hδ : 0 ≤ δ) (hk₁ : 0 < k₁) (hk : k₁ < k₂) (hstrict : 1 < A ∨ 0 < δ) :
    (∫ s in Ioi (0 : ℝ), leftMeanBranchDensity A k₂ δ s) /
      (∫ s in Ioi (0 : ℝ), rightMeanBranchDensity A k₂ δ s) <
    (∫ s in Ioi (0 : ℝ), leftMeanBranchDensity A k₁ δ s) /
      (∫ s in Ioi (0 : ℝ), rightMeanBranchDensity A k₁ δ s) := by
  let w := rightMeanBranchDensity A k₁ δ
  let f := meanOddsWeight A δ
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hβ := add_pos_of_pos_of_nonneg (mul_pos hA₀ hk₁) hδ
  have hw : Integrable w levelVolume := right_mean_branch_integrable hA₀ hk₁ hβ
  have hwpos (s : ℝ) (hs : s ∈ Ioi 0) : 0 < w s := rightBranch_pos hA₀ hs
  have hwnon (s : ℝ) (hs : s ∈ Ioi 0) : 0 ≤ w s := (hwpos s hs).le
  have hwm := hw.aemeasurable
  let ν : FiniteMeasure ℝ := ⟨levelDensityMeasure w, levelDensity_finite hw hwnon⟩
  have hA' : 0 < (ν : Measure ℝ) (Ioo 1 2) :=
    levelDensity_pos_interval hwm hwpos (by norm_num) (by norm_num)
  have hB' : 0 < (ν : Measure ℝ) (Ioo 3 4) :=
    levelDensity_pos_interval hwm hwpos (by norm_num) (by norm_num)
  have hne : ν ≠ 0 := by
    intro h
    simp [h] at hA'
  have hfi : Integrable f (ν : Measure ℝ) := by
    apply (levelDensity_integrable_iff hwm hwnon).2
    refine (left_mean_branch_integrable hA₀ hk₁ hβ).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [branch_odds_identity hA₀ hs]
    exact mul_comm _ _
  have hsep (x : ℝ) (hx : x ∈ Ioo (1:ℝ) 2) (y : ℝ) (hy : y ∈ Ioo (3:ℝ) 4) :
      x < y ∧ f x < f y := by
    have hxy := hx.2.trans ((by norm_num : (2:ℝ)<3).trans hy.1)
    exact ⟨hxy,meanOddsWeight_strictMono hA hδ hstrict (zero_lt_one.trans hx.1)
      ((by norm_num : (0:ℝ)<3).trans hy.1) hxy⟩
  have H := finite_positive_level_tilt ν hne hfi (sub_pos.mpr hk)
    (levelDensity_ae_nonneg w) (meanOddsWeight_Ici hA hδ hstrict) hA' hB' hsep
  have hI (g : ℝ → ℝ) : (∫ s, g s ∂(ν : Measure ℝ)) =
      ∫ s, w s * g s ∂levelVolume := levelDensity_integral hwm hwnon g
  have hmass : (ν.mass : ℝ) = ∫ s, w s ∂levelVolume := by
    have h := hI (fun _ => (1:ℝ))
    simpa [integral_const, measureReal_def, ← FiniteMeasure.ennreal_mass] using h
  rw [hI,hI,hI,hmass] at H
  have hnum₁ : (∫ s, w s * f s ∂levelVolume) =
      ∫ s in Ioi (0 : ℝ), leftMeanBranchDensity A k₁ δ s := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [branch_odds_identity hA₀ hs]
    exact mul_comm _ _
  have hnum₂ : (∫ s, w s * (f s * Real.exp (-(k₂-k₁)*s)) ∂levelVolume) =
      ∫ s in Ioi (0 : ℝ), leftMeanBranchDensity A k₂ δ s := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [leftBranch_exponential_tilt A k₁ k₂ δ s,branch_odds_identity hA₀ hs]
    change w s * (f s * Real.exp (-(k₂-k₁)*s)) = f s * w s * Real.exp (-(k₂-k₁)*s)
    ring
  have hden₂ : (∫ s, w s * Real.exp (-(k₂-k₁)*s) ∂levelVolume) =
      ∫ s in Ioi (0 : ℝ), rightMeanBranchDensity A k₂ δ s := by
    apply integral_congr_ae
    filter_upwards with s
    rw [rightBranch_exponential_tilt A k₁ k₂ δ s]
  rwa [hnum₁,hnum₂,hden₂] at H

#print axioms shifted_mean_level_odds_decrease
end
end BetaTails
