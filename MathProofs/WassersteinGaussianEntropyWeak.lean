import MathProofs.WassersteinGaussianSourceJointMeasurable

/-! Full local weak entropy derivative on every positive heat slice,
for any original admissible L² velocity, not only a chosen measurable
pointwise representative. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianSourceEntropy_weakDerivative_admissible {d q : ℕ}
    {Ω U : Set (Coord d)} (hΩ : MeasurableSet Ω) (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    (hK : IsCompact (closure U))
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ] [IsFiniteMeasure (phaseMeasure Ω κ)]
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    {D : Set (Coord q)} (hD : IsCompact D)
    (hκ : ∀ᵐ x ∂volume.restrict Ω, κ x Dᶜ = 0)
    {τ : Coord d → ℝ} (hτ : ContDiff ℝ ∞ τ)
    {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hR : 0 ≤ R)
    (hτa : ∀ x ∈ closure U, a ≤ τ x) (hτb : ∀ x ∈ closure U, τ x ≤ b)
    (hDsq : ∀ y ∈ D, heatNormSq y ≤ R) (i : Fin d) :
    weakDirectionalDerivative volume U (Pi.single i 1)
      (U.indicator (fun x ↦ ∫ z, let r := gaussianSourceDensity τ κ x z; r*Real.log r))
      (U.indicator (fun x ↦ ∫ z, (1+Real.log (gaussianSourceDensity τ κ x z)) *
        gaussianSourceDensityDeriv τ κ v i x z)) := by
  let w (i : Fin d) := (hv.1 i).mk (v i)
  have mhw (j : Fin d) : Measurable (w j) := (hv.1 j).stronglyMeasurable_mk.measurable
  have ew (j : Fin d) : v j =ᵐ[phaseMeasure Ω κ] w j := (hv.1 j).ae_eq_mk
  have eqw : ∀ᵐ p ∂phaseMeasure Ω κ, ∀ j, v j p = w j p := ae_all_iff.mpr ew
  have hw : AdmissibleVelocity Ω κ w := by
    refine ⟨fun j ↦ (mhw j).aestronglyMeasurable,?_,?_⟩
    · rw [← kineticAction_congr_fields eqw]; exact hv.2.1
    · intro j ψ hψ hc hs
      rw [← hv.2.2 j ψ hψ hc hs]
      apply integral_congr_ae
      filter_upwards [ew j] with p hp
      change v j p = w j p at hp
      rw [hp]
  have W := gaussianSourceEntropy_weakDerivative hΩ hU hUΩ hK hw hD hκ hτ ha hab hR hτa hτb hDsq i (mhw i)
  have hx : ∀ᵐ x ∂volume, x ∈ Ω → (fun y ↦ v i (x,y)) =ᵐ[κ x] (fun y ↦ w i (x,y)) :=
    (ae_restrict_iff' hΩ).mp (Measure.ae_ae_of_ae_compProd (ew i))
  have EE : (U.indicator (fun x ↦ ∫ z, (1+Real.log (gaussianSourceDensity τ κ x z))*
      gaussianSourceDensityDeriv τ κ v i x z)) =ᵐ[volume]
    (U.indicator (fun x ↦ ∫ z, (1+Real.log (gaussianSourceDensity τ κ x z))*
      gaussianSourceDensityDeriv τ κ w i x z)) := by
    filter_upwards [hx] with x hx'
    by_cases h : x ∈ U
    · simp only [indicator_of_mem h]
      apply integral_congr_ae
      exact Eventually.of_forall fun z ↦ by
        change (1+Real.log (gaussianSourceDensity τ κ x z))*gaussianSourceDensityDeriv τ κ v i x z =
          (1+Real.log (gaussianSourceDensity τ κ x z))*gaussianSourceDensityDeriv τ κ w i x z
        apply congrArg (fun r : ℝ ↦ (1+Real.log (gaussianSourceDensity τ κ x z))*r)
        unfold gaussianSourceDensityDeriv
        apply integral_congr_ae
        filter_upwards [hx' (hUΩ h)] with y yy
        change v i (x,y) = w i (x,y) at yy
        rw [yy]
    · simp [h]
  intro ψ hψ hc hs
  have e := EE.mono fun x hx ↦ congrArg (fun y : ℝ ↦ y*ψ x) hx
  rw [integral_congr_ae e]
  exact W ψ hψ hc hs

#print axioms gaussianSourceEntropy_weakDerivative_admissible
end
end WassersteinHarmonicMapUniqueness
