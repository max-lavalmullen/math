import MathProofs.WassersteinPhaseWeakDisintegration

/-! Fubini on the phase law preserves L¹ for the integrated source
coefficient, including jointly a.e. measurable velocity representatives. -/
open MeasureTheory ProbabilityTheory Set Filter
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem integral_fiber_integrable {d q : ℕ} {Ω : Set (Coord d)}
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ]
    {F : Phase d q → ℝ} (hF : Integrable F (phaseMeasure Ω κ)) :
    Integrable (fun x ↦ ∫ y, F (x,y) ∂κ x) (volume.restrict Ω) := by
  let μ : Measure (Coord d) := volume.restrict Ω
  let Fm := hF.aestronglyMeasurable.mk F
  have hFm : StronglyMeasurable Fm := hF.aestronglyMeasurable.stronglyMeasurable_mk
  have EF : F =ᵐ[μ.compProd κ] Fm := hF.aestronglyMeasurable.ae_eq_mk
  have Fae : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, F (x,y) = Fm (x,y) :=
    Measure.ae_ae_of_ae_compProd EF
  have T : AEStronglyMeasurable (fun x ↦ ∫ y, F (x,y) ∂κ x) μ := by
    have M := StronglyMeasurable.integral_kernel_prod_right (κ := κ) (f := fun x y ↦ Fm (x,y)) hFm
    apply M.aestronglyMeasurable.congr
    exact Fae.mono fun x hx ↦ (integral_congr_ae hx).symm
  have I := ((Measure.integrable_compProd_iff hF.aestronglyMeasurable).mp hF).2
  exact I.mono' T (Eventually.of_forall fun x ↦ norm_integral_le_integral_norm _)

theorem indicator_integral_fiber_integrable {d q : ℕ} {Ω U : Set (Coord d)}
    (hΩ : MeasurableSet Ω) (hUΩ : U ⊆ Ω)
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ] {F : Phase d q → ℝ}
    (hF : Integrable (fun p : Phase d q ↦ U.indicator (fun _ ↦ F p) p.1) (phaseMeasure Ω κ)) :
    Integrable (U.indicator (fun x ↦ ∫ y, F (x,y) ∂κ x)) volume := by
  have I := integral_fiber_integrable hF
  refine ((integrable_indicator_iff hΩ).mpr I).congr (Eventually.of_forall fun x ↦ ?_)
  by_cases h : x ∈ U
  · simp [h,hUΩ h]
  · by_cases h' : x ∈ Ω <;> simp [h,h']

#print axioms integral_fiber_integrable
#print axioms indicator_integral_fiber_integrable
end
end WassersteinHarmonicMapUniqueness
