import MathProofs.WassersteinPhaseFiberIntegrability
import Mathlib.Probability.Kernel.Composition.Prod

/-! Exact Fubini identification for adjoining independent noise to a
phase law. Keeping the source coordinate permits fiberwise conditioning. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

theorem phaseNoise_assoc_map (μ : Measure X) [SFinite μ]
    (κ : Kernel X Y) [IsMarkovKernel κ] (ν : Measure Z) [IsProbabilityMeasure ν] :
    ((μ.compProd κ).prod ν).map
      (MeasurableEquiv.prodAssoc : ((X × Y) × Z) ≃ᵐ (X × (Y × Z))) =
        μ.compProd (κ ×ₖ Kernel.const X ν) := by
  let A : ((X × Y) × Z) ≃ᵐ (X × (Y × Z)) := MeasurableEquiv.prodAssoc
  change ((μ.compProd κ).prod ν).map A = μ.compProd (κ ×ₖ Kernel.const X ν)
  ext M hM
  rw [Measure.map_apply A.measurable hM,Measure.prod_apply (A.measurable hM),
    Measure.compProd_apply hM]
  have H : Measurable (fun p : X × Y ↦ ν (Prod.mk p ⁻¹' (A ⁻¹' M))) := by
    simpa using Kernel.measurable_kernel_prodMk_left (κ := Kernel.const _ ν) (A.measurable hM)
  rw [Measure.lintegral_compProd H]
  apply lintegral_congr
  intro x
  rw [Kernel.prod_apply,Kernel.const_apply,Measure.prod_apply (measurable_prodMk_left hM)]
  rfl

theorem integral_phaseNoise_fibers (μ : Measure X) [SFinite μ]
    (κ : Kernel X Y) [IsMarkovKernel κ] (ν : Measure Z) [IsProbabilityMeasure ν]
    (F : (X × Y) × Z → ℝ) (hMF : Measurable F) (hF : Integrable F ((μ.compProd κ).prod ν)) :
    (∫ p, F p ∂((μ.compProd κ).prod ν)) =
      ∫ x, ∫ p : Y × Z, F ((x,p.1),p.2) ∂((κ x).prod ν) ∂μ := by
  let A : ((X × Y) × Z) ≃ᵐ (X × (Y × Z)) := MeasurableEquiv.prodAssoc
  let G : X × (Y × Z) → ℝ := F ∘ A.symm
  have hG : Measurable G := hMF.comp A.symm.measurable
  have hg : Integrable G (μ.compProd (κ ×ₖ Kernel.const X ν)) := by
    rw [← phaseNoise_assoc_map μ κ ν]
    apply (integrable_map_measure hG.aestronglyMeasurable A.measurable.aemeasurable).mpr
    simpa [G,Function.comp_def] using hF
  have E : (∫ p, G p ∂μ.compProd (κ ×ₖ Kernel.const X ν)) =
      ∫ p, F p ∂((μ.compProd κ).prod ν) := by
    rw [← phaseNoise_assoc_map μ κ ν,
      integral_map A.measurable.aemeasurable hG.aestronglyMeasurable]
    simp [G]
  rw [← E,Measure.integral_compProd hg]
  simp only [Kernel.prod_apply,Kernel.const_apply]
  rfl

#print axioms phaseNoise_assoc_map
#print axioms integral_phaseNoise_fibers
end
end WassersteinHarmonicMapUniqueness
