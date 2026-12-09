import MathProofs.BetaFiniteTilt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Weighted Lebesgue measure on the positive level range, with exact mass
and integrability transports and positive weight on subintervals. -/
namespace BetaTails
open Set MeasureTheory

noncomputable section

def levelVolume : Measure ℝ := volume.restrict (Ioi 0)

def levelDensityMeasure (w : ℝ → ℝ) : Measure ℝ :=
  levelVolume.withDensity (fun s => ENNReal.ofReal (w s))

theorem levelDensity_integrable_iff {w f : ℝ → ℝ}
    (hm : AEMeasurable w levelVolume) (hw : ∀ s ∈ Ioi 0, 0 ≤ w s) :
    Integrable f (levelDensityMeasure w) ↔ Integrable (fun s => w s * f s) levelVolume := by
  unfold levelDensityMeasure
  rw [integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [ENNReal.toReal_ofReal (hw s hs),smul_eq_mul]

theorem levelDensity_integral {w : ℝ → ℝ}
    (hm : AEMeasurable w levelVolume) (hw : ∀ s ∈ Ioi 0, 0 ≤ w s) (f : ℝ → ℝ) :
    (∫ s, f s ∂levelDensityMeasure w) = ∫ s, w s * f s ∂levelVolume := by
  unfold levelDensityMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) f]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [ENNReal.toReal_ofReal (hw s hs),smul_eq_mul]

theorem levelDensity_finite {w : ℝ → ℝ} (hw : Integrable w levelVolume)
    (hn : ∀ s ∈ Ioi 0, 0 ≤ w s) : IsFiniteMeasure (levelDensityMeasure w) := by
  apply (integrable_const_iff_isFiniteMeasure (show (1:ℝ) ≠ 0 by norm_num)).1
  apply (levelDensity_integrable_iff hw.aemeasurable hn).2
  simpa using hw

theorem levelDensity_ae_nonneg (w : ℝ → ℝ) :
    ∀ᵐ s ∂levelDensityMeasure w, s ∈ Ici (0 : ℝ) := by
  have h : ∀ᵐ s ∂levelVolume, s ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  have h' : ∀ᵐ s ∂levelDensityMeasure w, s ∈ Ioi (0 : ℝ) :=
    (withDensity_absolutelyContinuous levelVolume (fun s => ENNReal.ofReal (w s))).ae_le h
  exact h'.mono (fun s hs => show 0 ≤ s from (show 0 < s from hs).le)

theorem levelDensity_pos_interval {w : ℝ → ℝ} (hm : AEMeasurable w levelVolume)
    (hw : ∀ s ∈ Ioi 0, 0 < w s) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < levelDensityMeasure w (Ioo a b) := by
  unfold levelDensityMeasure
  by_contra! hz
  have he : levelVolume ({x | ENNReal.ofReal (w x) ≠ 0} ∩ Ioo a b) = 0 :=
    (withDensity_apply_eq_zero' hm.ennreal_ofReal).mp (le_antisymm hz (zero_le _))
  have hsub : Ioo a b ⊆ Ioi (0 : ℝ) := fun s hs => ha.trans_lt hs.1
  have hEq : {x | ENNReal.ofReal (w x) ≠ 0} ∩ Ioo a b = Ioo a b := by
    exact Set.inter_eq_right.mpr (fun s hs => (ENNReal.ofReal_pos.mpr (hw s (hsub hs))).ne')
  rw [hEq,levelVolume,Measure.restrict_apply measurableSet_Ioo,Set.inter_eq_left.mpr hsub,
    Real.volume_Ioo] at he
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' he

#print axioms levelDensity_integrable_iff
#print axioms levelDensity_integral
#print axioms levelDensity_finite
#print axioms levelDensity_pos_interval
end
end BetaTails
