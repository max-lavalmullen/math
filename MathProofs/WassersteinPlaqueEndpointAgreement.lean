import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A null set of bad law representatives stays null after either
endpoint shift. This is independent of any continuity of the kernel. -/
open MeasureTheory MeasureTheory.Measure Set Filter
namespace WassersteinHarmonicMapUniqueness

theorem a_e_shifted_plaque_endpoint {P : ℝ → Prop} {s : ℝ}
    (h : ∀ᵐ u ∂((volume : Measure ℝ).restrict (Ioc 0 s)), P u) (k : ℝ) :
    ∀ᵐ u ∂(volume : Measure ℝ), u+k ∈ Ioc 0 s → P (u+k) := by
  have h' := (ae_restrict_iff' measurableSet_Ioc).mp h
  exact (measurePreserving_add_right (volume : Measure ℝ) k).quasiMeasurePreserving.ae h'

theorem a_e_two_shifted_plaque_endpoints {P : ℝ → Prop} {s : ℝ}
    (h : ∀ᵐ u ∂((volume : Measure ℝ).restrict (Ioc 0 s)), P u) (k δ : ℝ) :
    ∀ᵐ u ∂(volume : Measure ℝ),
      u-k ∈ Ioc 0 s → u+δ-k ∈ Ioc 0 s → P (u-k) ∧ P (u+δ-k) := by
  filter_upwards [a_e_shifted_plaque_endpoint h (-k),a_e_shifted_plaque_endpoint h (δ-k)] with u h₁ h₂ m₁ m₂
  refine ⟨by simpa only [sub_eq_add_neg] using h₁ (by simpa only [sub_eq_add_neg] using m₁),?_⟩
  have eq : u+(δ-k) = u+δ-k := by abel
  rw [eq] at h₂
  exact h₂ m₂

theorem plaque_shifted_action_interval (A : ℝ → ℝ) (a b k : ℝ) :
    (∫ t in Ioc (a-k) (b-k), A (t+k) ∂volume) = ∫ u in Ioc a b, A u ∂volume := by
  rw [← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc]
  rw [← integral_add_right_eq_self ((Ioc a b).indicator A) k]
  apply integral_congr_ae
  refine ae_of_all _ fun t ↦ ?_
  change (Ioc (a-k) (b-k)).indicator (fun t ↦ A (t+k)) t = (Ioc a b).indicator A (t+k)
  by_cases ht : t+k ∈ Ioc a b
  · have h : t ∈ Ioc (a-k) (b-k) := ⟨sub_lt_iff_lt_add.mpr ht.1,le_sub_iff_add_le.mpr ht.2⟩
    rw [indicator_of_mem ht,indicator_of_mem h]
  · have h : t ∉ Ioc (a-k) (b-k) := fun h ↦
      ht ⟨sub_lt_iff_lt_add.mp h.1,le_sub_iff_add_le.mp h.2⟩
    rw [indicator_of_notMem ht,indicator_of_notMem h]

#print axioms a_e_shifted_plaque_endpoint
#print axioms a_e_two_shifted_plaque_endpoints
#print axioms plaque_shifted_action_interval
end WassersteinHarmonicMapUniqueness
