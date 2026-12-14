import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The graph shear preserves volume even for merely measurable heights. -/
open MeasureTheory MeasureTheory.Measure Set Filter
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem graphShear_measurePreserving {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {g : X → ℝ} (mg : Measurable g) :
    MeasurePreserving (fun z : X × ℝ ↦ (z.1,z.2+g z.1))
      (μ.prod (volume : Measure ℝ)) (μ.prod volume) := by
  apply MeasurePreserving.skew_product (g:=fun x t ↦ t+g x) (MeasurePreserving.id μ)
    (measurable_snd.add (mg.comp measurable_fst))
  exact Eventually.of_forall fun x ↦ (measurePreserving_add_right (volume : Measure ℝ) (g x)).map_eq

#print axioms graphShear_measurePreserving
end
end WassersteinHarmonicMapUniqueness
