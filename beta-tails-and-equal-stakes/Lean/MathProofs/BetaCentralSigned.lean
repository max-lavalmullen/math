import MathProofs.BetaCentralConcentration
import MathProofs.BetaLaplaceVariation

/-! Exact signed Laplace numerator for every level set of the central beta tail. -/
namespace BetaTails
open Set MeasureTheory Filter
noncomputable section

theorem leftAtLevel_mono {A : ℝ} (hA : 0 < A) : Monotone (leftAtLevel A) := by
  intro s t h
  by_cases hs : 0 < s
  · exact (leftAtLevel_strictMono hA).monotoneOn hs (hs.trans_le h) h
  · have he : leftAtLevel A s = 0 := by simp [leftAtLevel,hs]
    rw [he]
    by_cases ht : 0 < t
    · exact (leftAtLevel_spec hA ht).1.1.le
    · simp [leftAtLevel,ht]

theorem rightAtLevel_mono {A : ℝ} (hA : 0 < A) : Monotone (rightAtLevel A) := by
  intro s t h
  by_cases hs : 0 < s
  · exact (rightAtLevel_strictMono hA).monotoneOn hs (hs.trans_le h) h
  · have he : rightAtLevel A s = 0 := by simp [rightAtLevel,hs]
    rw [he]
    by_cases ht : 0 < t
    · exact (rightAtLevel_spec hA ht).1.1.le
    · simp [rightAtLevel,ht]

theorem beta_central_density_measurable {A κ : ℝ} (hA : 0 < A) :
    Measurable (betaCentralDensity A κ) := by
  have hL := (leftAtLevel_mono hA).measurable
  have hR := (rightAtLevel_mono hA).measurable
  unfold betaCentralDensity leftMeanBranchDensity rightMeanBranchDensity
  simp only [Real.rpow_zero,mul_one]
  fun_prop

theorem beta_central_marker_measurable {A z : ℝ} (hA : 0 < A) :
    Measurable (betaCentralMarker A z) := by
  have hL := (leftAtLevel_mono hA).measurable
  have hR := (rightAtLevel_mono hA).measurable
  unfold betaCentralMarker betaCentralFraction meanOddsWeight
  simp only [Real.rpow_zero,mul_one]
  apply Measurable.indicator _ measurableSet_Ioi
  fun_prop

theorem beta_central_marker_range {A z s : ℝ} (hA : 0 < A) (hz : 0 < z) :
    betaCentralMarker A z s ∈ Icc 0 1 := by
  by_cases hs : s ∈ Ioi z
  · rw [betaCentralMarker,indicator_of_mem hs]
    refine ⟨(beta_central_fraction_pos hA (hz.trans hs)).le,?_⟩
    unfold betaCentralFraction
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (odds_weight_pos hA (hz.trans hs)).le)
  · rw [betaCentralMarker,indicator_of_notMem hs]
    exact ⟨le_rfl,zero_le_one⟩

def betaCentralSigned (A z ℓ s : ℝ) :=
  betaCentralDensity A 0 s * (betaCentralMarker A z s-ℓ)

theorem beta_central_signed_integrable {A z k ℓ : ℝ} (hA : 0 < A) (hz : 0 < z) (hk : 0 < k) :
    Integrable (fun s => betaCentralDensity A k s * (betaCentralMarker A z s-ℓ)) levelVolume := by
  have hDi := beta_central_density_integrable hA hk
  have hm := beta_central_marker_measurable (z := z) hA
  have hmeas : AEStronglyMeasurable (fun s => betaCentralMarker A z s-ℓ) levelVolume :=
    (hm.sub measurable_const).aestronglyMeasurable
  have hB : ∀ᵐ s ∂levelVolume, ‖betaCentralMarker A z s-ℓ‖ ≤ 1+|ℓ| := by
    apply ae_of_all
    intro s
    rw [Real.norm_eq_abs]
    have h := beta_central_marker_range (s := s) hA hz
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg h.1]; linarith [h.2])
  simpa only [mul_comm] using hDi.bdd_mul' hmeas hB

theorem beta_central_signed_tilt {A z k ℓ s : ℝ} :
    betaCentralSigned A z ℓ s * Real.exp (-k*s) =
      betaCentralDensity A k s * (betaCentralMarker A z s-ℓ) := by
  unfold betaCentralSigned
  rw [show betaCentralDensity A k s =
    betaCentralDensity A 0 s * Real.exp (-k*s) by simpa only [sub_zero] using beta_central_density_tilt A 0 k s]
  ring

theorem beta_central_signed_admissible {A z ℓ : ℝ} (hA : 0 < A) (hz : 0 < z) :
    LaplaceAdmissible (betaCentralSigned A z ℓ) := by
  have hD := beta_central_density_measurable (κ := 0) hA
  have hG := beta_central_marker_measurable (z := z) hA
  refine ⟨(hD.mul (hG.sub measurable_const)).aemeasurable,fun k hk => ?_⟩
  exact (beta_central_signed_integrable (ℓ := ℓ) hA hz hk).congr
    (ae_of_all _ fun s => (beta_central_signed_tilt (s := s)).symm)

theorem beta_central_signed_formula {A z ℓ k : ℝ} (hA : 0 < A) (hz : 0 < z) (hk : 0 < k) :
    SignedLaplace (betaCentralSigned A z ℓ) k =
      (∫ s in Ioi z, rightMeanBranchDensity A k 0 s) -
        ℓ * ∫ s, betaCentralDensity A k s ∂levelVolume := by
  have hDi := beta_central_density_integrable hA hk
  have hm := beta_central_marker_measurable (z := z) hA
  have hMark : Integrable (fun s => betaCentralMarker A z s * betaCentralDensity A k s) levelVolume := by
    apply hDi.bdd_mul' hm.aestronglyMeasurable
    exact ae_of_all _ fun s => by
      have h := beta_central_marker_range (s := s) hA hz
      simpa only [Real.norm_of_nonneg h.1] using h.2
  unfold SignedLaplace
  simp only [beta_central_signed_tilt]
  rw [← beta_central_marked_integral (κ := k) hA hz,← integral_const_mul,
    ← integral_sub hMark (hDi.const_mul ℓ)]
  congr 1
  funext s
  ring

#print axioms beta_central_signed_admissible
#print axioms beta_central_signed_formula
end
end BetaTails
