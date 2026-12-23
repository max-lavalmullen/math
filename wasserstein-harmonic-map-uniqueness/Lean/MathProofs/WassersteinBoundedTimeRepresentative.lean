import MathProofs.WassersteinWeakDerivativeMollification

/-! A bounded nonnegative weak Poisson time needs an everywhere Borel
version to apply the two-point EVI. Modifying null points does not
change the test or its weak gradient. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E]
  {μ : Measure E} {Ω : Set E}

theorem nonnegative_time_borel_version {f : E → ℝ} {R : ℝ} (r0 : 0 ≤ R)
    (iF : MemLp f 2 μ) (bound : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ R)
    {w : E → E → ℝ} (weak : ∀ z, weakDirectionalDerivative μ Ω z f (w z)) :
    ∃ g : E → ℝ, Measurable g ∧ MemLp g 2 μ ∧ g =ᵐ[μ] f ∧
      (∀ x, 0 ≤ g x ∧ ‖g x‖ ≤ R) ∧
      ∀ z, weakDirectionalDerivative μ Ω z g (w z) := by
  let h := iF.1.mk f
  let g (x : E) := max 0 (min R (h x))
  have mh : Measurable h := iF.1.stronglyMeasurable_mk.measurable
  have mg : Measurable g := measurable_const.max (measurable_const.min mh)
  have eg : g =ᵐ[μ] f := by
    filter_upwards [iF.1.ae_eq_mk,bound] with x eq hx
    unfold g
    rw [show h x = f x from eq.symm,min_eq_right hx.2,max_eq_right hx.1]
  have gb (x : E) : 0 ≤ g x ∧ ‖g x‖ ≤ R := by
    have hn : 0 ≤ g x := le_max_left _ _
    exact ⟨hn,by rw [Real.norm_of_nonneg hn]; exact max_le r0 (min_le_left _ _)⟩
  refine ⟨g,mg,(memLp_congr_ae eg).mpr iF,eg,gb,?_⟩
  intro z ψ ms cs ss
  rw [integral_congr_ae (eg.mono (fun x h ↦ congrArg (fun y ↦ y*fderiv ℝ ψ x z) h))]
  exact weak z ψ ms cs ss

#print axioms nonnegative_time_borel_version
end
end WassersteinHarmonicMapUniqueness
