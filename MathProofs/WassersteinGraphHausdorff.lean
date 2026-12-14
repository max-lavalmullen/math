import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! The exceptional set of tangential Lebesgue measure zero remains
a surface-null set after a Lipschitz graph parametrization. Conversely,
a Lipschitz left inverse recovers tangential nullity. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped NNReal ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
    [(volume : Measure X).IsAddHaarMeasure]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "D" => (Module.finrank ℝ X : ℝ)

theorem vertical_hausdorff_volume_zero_iff (S : Set X) :
    μH[D] S = 0 ↔ volume S = 0 := by
  rw [isAddLeftInvariant_eq_smul (μH[D] : Measure X) volume, Measure.smul_apply]
  change ((addHaarScalarFactor (μH[D] : Measure X) volume : ℝ≥0) : ℝ≥0∞) * volume S = 0 ↔
    volume S = 0
  have nz := (addHaarScalarFactor_pos_of_isAddHaarMeasure (μH[D] : Measure X) volume).ne'
  simp [mul_eq_zero,nz]

theorem vertical_lipschitz_surface_null {F : X → Y} {K : ℝ≥0}
    (lip : LipschitzWith K F) {S : Set X} (h : volume S = 0) :
    μH[D] (F '' S) = 0 := by
  have bound := lip.hausdorffMeasure_image_le (show 0 ≤ D by positivity) S
  rw [(vertical_hausdorff_volume_zero_iff S).2 h,mul_zero] at bound
  exact le_antisymm bound (zero_le _)

theorem vertical_bilip_surface_null_iff {F : X → Y} {P : Y → X} {K L : ℝ≥0}
    (lip : LipschitzWith K F) (lipP : LipschitzWith L P) {S : Set X}
    (inv : ∀ x ∈ S, P (F x) = x) :
    μH[D] (F '' S) = 0 ↔ volume S = 0 := by
  refine ⟨?_, vertical_lipschitz_surface_null lip⟩
  intro h
  apply (vertical_hausdorff_volume_zero_iff S).1
  have bound := lipP.hausdorffMeasure_image_le (show 0 ≤ D by positivity) (F '' S)
  rw [h,mul_zero] at bound
  apply le_antisymm _ (zero_le _)
  refine (measure_mono ?_).trans bound
  exact fun x hx ↦ ⟨F x,mem_image_of_mem F hx,inv x hx⟩

theorem vertical_graph_surface_null_iff [SecondCountableTopology X]
    {g : X → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (S : Set X) :
    μH[D] ((fun x ↦ (x,g x)) '' S) = 0 ↔ volume S = 0 :=
  vertical_bilip_surface_null_iff ((LipschitzWith.id : LipschitzWith 1 (id : X → X)).prodMk hg)
    LipschitzWith.prod_fst (fun _ _ ↦ rfl)

#print axioms vertical_bilip_surface_null_iff
#print axioms vertical_graph_surface_null_iff
end
end WassersteinHarmonicMapUniqueness
