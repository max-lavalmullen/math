import MathProofs.WassersteinPhaseFiberIntegrability
import MathProofs.WassersteinSquareMoment
import MathProofs.WassersteinPhaseMixture

/-! Fiberwise averaging of a square-integrable observable is L²
under the source measure. This uses no disk geometry. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
theorem integral_fiber_memLp_two {d q : ℕ} {U : Set (Coord d)}
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ]
    [IsFiniteMeasure (phaseMeasure U κ)] {F : Phase d q → ℝ}
    (hF : MemLp F 2 (phaseMeasure U κ)) :
    MemLp (fun x ↦ ∫ y,F (x,y) ∂κ x) 2 ((volume : Measure (Coord d)).restrict U) := by
  have h₁ := hF.integrable (by norm_num)
  have G := integral_fiber_integrable h₁
  have h₂ := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF
  have Q := integral_fiber_integrable h₂
  have A := ((Measure.integrable_compProd_iff h₂.aestronglyMeasurable).mp h₂).1
  have M := Measure.ae_ae_of_ae_compProd hF.aestronglyMeasurable.ae_eq_mk
  apply (memLp_two_iff_integrable_sq G.aestronglyMeasurable).mpr
  refine Q.mono' (G.aestronglyMeasurable.aemeasurable.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [A,M] with x hx hm
  have asm : AEStronglyMeasurable (fun y ↦ F (x,y)) (κ x) :=
    (hF.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
      (hm.mono fun y hy ↦ hy.symm)
  have F₂ := (memLp_two_iff_integrable_sq asm).mpr hx
  have H := square_moment_flux_sq_bound (memLp_const (1:ℝ) : MemLp (fun _ : Coord q ↦ (1:ℝ)) 2 (κ x)) F₂
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa using H

#print axioms integral_fiber_memLp_two
end
end WassersteinHarmonicMapUniqueness
