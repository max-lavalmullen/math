import MathProofs.BetaFiniteLikelihood
import MathProofs.BetaMeanCDF

/-! A strict upper-tail comparison under a strictly decreasing likelihood ratio. -/
namespace BetaTails
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000

theorem level_upper_tail_comparison {w w₂ v : ℝ → ℝ} {z : ℝ}
    (hz : 0 < z) (hwi : Integrable w levelVolume) (hwi₂ : Integrable w₂ levelVolume)
    (hw : ∀ y ∈ Ioi 0, 0 < w y) (hw₂ : ∀ y ∈ Ioi 0, 0 < w₂ y)
    (htilt : ∀ y ∈ Ioi 0, w y*v y = w₂ y) (hv : StrictAntiOn v (Ici 0)) :
    (∫ y in Ioi z, w₂ y) / (∫ y in Ioi (0:ℝ), w₂ y) <
      (∫ y in Ioi z, w y) / (∫ y in Ioi (0:ℝ), w y) := by
  let f := (Ioi z).indicator (fun _ : ℝ => (1:ℝ))
  have hn (y : ℝ) (hy : y ∈ Ioi 0) := (hw y hy).le
  let ν : FiniteMeasure ℝ := ⟨levelDensityMeasure w,levelDensity_finite hwi hn⟩
  have hA : 0 < (ν : Measure ℝ) (Ioo 0 z) :=
    levelDensity_pos_interval hwi.aemeasurable hw le_rfl hz
  have hB : 0 < (ν : Measure ℝ) (Ioo z (z+1)) :=
    levelDensity_pos_interval hwi.aemeasurable hw hz.le (by linarith)
  have hne : ν ≠ 0 := by intro h; simp [h] at hA
  have hfi : Integrable f (ν : Measure ℝ) :=
    (integrable_const (1:ℝ)).indicator measurableSet_Ioi
  have hvi : Integrable v (ν : Measure ℝ) := by
    apply (levelDensity_integrable_iff hwi.aemeasurable hn).2
    apply hwi₂.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using (htilt y hy).symm
  have hfvi : Integrable (fun y => f y*v y) (ν : Measure ℝ) := by
    refine (hvi.indicator (measurableSet_Ioi (a := z))).congr (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ Ioi z <;> simp [f,hy]
  have hmono : MonotoneOn f (Ici 0) := by
    intro x _ y _ hxy
    by_cases hx : x ∈ Ioi z
    · have hy : y ∈ Ioi z := (show z < x from hx).trans_le hxy
      simp [f,hx,hy]
    · by_cases hy : y ∈ Ioi z <;> simp [f,hx,hy]
  have hs (x : ℝ) (hx : x ∈ Ioo (0:ℝ) z) (y : ℝ) (hy : y ∈ Ioo z (z+1)) :
      f x < f y ∧ v y < v x := by
    have hx' : x ∉ Ioi z := not_lt_of_ge hx.2.le
    have hy' : y ∈ Ioi z := hy.1
    exact ⟨by simp [f,hx',hy'],hv hx.1.le (hz.trans hy.1).le (hx.2.trans hy.1)⟩
  have hi (u : ℝ → ℝ) :
      (∫ y, u y ∂(ν : Measure ℝ)) = ∫ y, w y*u y ∂levelVolume :=
    levelDensity_integral hwi.aemeasurable hn u
  have hmass : (ν.mass : ℝ) = ∫ y, w y ∂levelVolume := by
    have h := hi (fun _ => (1:ℝ))
    simpa [integral_const,measureReal_def,← FiniteMeasure.ennreal_mass] using h
  have hr (u : ℝ → ℝ) :
      (∫ y, (Ioi z).indicator u y ∂levelVolume) = ∫ y in Ioi z, u y := by
    rw [integral_indicator measurableSet_Ioi,levelVolume,Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_left.mpr (show Ioi z ⊆ Ioi (0:ℝ) from fun _ hy => hz.trans hy)]
  have hfI : (∫ y, f y ∂(ν : Measure ℝ)) = ∫ y in Ioi z, w y := by
    rw [hi,← hr]
    congr 1
    funext y
    by_cases hy : y ∈ Ioi z <;> simp [f,hy]
  have hvI : (∫ y, v y ∂(ν : Measure ℝ)) = ∫ y in Ioi (0:ℝ), w₂ y := by
    rw [hi]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using htilt y hy
  have hfvI : (∫ y, f y*v y ∂(ν : Measure ℝ)) = ∫ y in Ioi z, w₂ y := by
    rw [hi,← hr]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    by_cases hz' : y ∈ Ioi z <;> simp [f,hz',htilt y hy]
  have hfpos : 0 < ∫ y in Ioi z, w y := by
    rw [← hfI]
    have hfN (y : ℝ) : 0 ≤ f y := by by_cases hy : y ∈ Ioi z <;> simp [f,hy]
    apply (integral_pos_iff_support_of_nonneg hfN hfi).2
    have hsub : Ioo z (z+1) ⊆ Function.support f := by
      intro y hy
      have hy' : y ∈ Ioi z := hy.1
      simp [Function.mem_support,f,hy']
    exact hB.trans_le (measure_mono hsub)
  have H := finite_level_likelihood_decrease ν hne hfi hvi hfvi (hfI.symm ▸ hfpos)
    (levelDensity_ae_nonneg w) hmono hv.antitoneOn hA hB hs
  rw [hfI,hvI,hfvI,hmass] at H
  unfold levelVolume at H
  have hwp := level_integral_pos hwi hw
  rw [div_lt_div_iff₀ hfpos hwp] at H
  rw [div_lt_div_iff₀ (level_integral_pos hwi₂ hw₂) hwp]
  simpa only [mul_comm (∫ y in Ioi (0:ℝ), w₂ y)] using H

#print axioms level_upper_tail_comparison
end
end BetaTails
