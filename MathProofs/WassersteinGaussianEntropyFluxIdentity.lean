import MathProofs.WassersteinGaussianFluxDivergence
import MathProofs.WassersteinGaussianWeakEntropyDensity
import MathProofs.WassersteinEntropyFluxGlobalParts

/-! The local source entropy coefficient equals the target flux-score
pairing when the three target integrability conditions are supplied.
This is the exact signal and sign used in the heat-defect estimate. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianEntropy_source_coefficient_eq_flux_score {d q : ℕ}
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ]
    {v : Fin d → Phase d q → Coord q} {τ : Coord d → ℝ}
    (i : Fin d) (x : Coord d) (hτ : 0 < τ x)
    (mV : ∀ j : Fin q, Measurable (fun y ↦ v i (x,y) j))
    (iV : ∀ j : Fin q, Integrable (fun y ↦ v i (x,y) j) (κ x))
    (iY : ∀ j : Fin q, Integrable (fun y : Coord q ↦ y j) (κ x)) :
    let s := Real.toNNReal (τ x)
    let hs : s ≠ 0 := (Real.toNNReal_pos.mpr hτ).ne'
    let a := fderiv ℝ τ x (Pi.single i 1)
    let ρ := observationDensity (gaussianHeatObservation s hs) (κ x)
    let J (j : Fin q) (z : Coord q) := gaussianEffectiveFlux hs (κ x) (fun y ↦ v i (x,y)) a z j
    let D (j : Fin q) (z : Coord q) := deriv (fun t ↦ J j (Function.update z j t)) (z j)
    (∀ j, Integrable (fun z ↦ (1+Real.log (ρ z))*(-D j z)) volume) →
    (∀ j, Integrable (fun z ↦ gaussianObservedScore hs (κ x) j z * J j z) volume) →
    (∀ j, Integrable (fun z ↦ (1+Real.log (ρ z))*J j z) volume) →
    (∫ z, (1+Real.log (gaussianSourceDensity τ κ x z))*gaussianSourceDensityDeriv τ κ v i x z) =
      ∑ j, ∫ z, gaussianObservedScore hs (κ x) j z * J j z := by
  intro s hs a ρ J D IF IG IH
  have hρ (z : Coord q) : 0 < ρ z := gaussianMass_positive hs (κ x) z
  have ρE (z : Coord q) : gaussianSourceDensity τ κ x z = ρ z :=
    gaussianSourceDensity_agrees x z hτ.le
  have hD (z : Coord q) : gaussianSourceDensityDeriv τ κ v i x z = -(∑ j,D j z) :=
    gaussianSourceDensityDeriv_eq_neg_div i x hτ z mV iV
  have hlog (j : Fin q) (z : Coord q) :
      HasDerivAt (fun t ↦ Real.log (ρ (Function.update z j t)))
        (gaussianObservedScore hs (κ x) j z) (z j) := by
    have H := gaussian_log_score hs (κ x) z j (iY j)
    have I := gaussianObservedScore_deriv hs (κ x) j z (iY j)
    change deriv (fun t ↦ Real.log (ρ (Function.update z j t))) (z j) =
      gaussianObservedScore hs (κ x) j z at I
    rw [← I]
    exact H.congr_deriv H.deriv.symm
  have hJ (j : Fin q) (z : Coord q) :
      HasDerivAt (fun t ↦ J j (Function.update z j t)) (D j z) (z j) := by
    have H := gaussianEffectiveFlux_derivative hs (κ x) j (mV j) (iV j) a z
    exact H.congr_deriv H.deriv.symm
  have hF (j : Fin q) := entropy_multiplier_target_parts_uncut j hρ (hlog j) (hJ j) (IF j) (IG j) (IH j)
  have I (z : Coord q) : (1+Real.log (gaussianSourceDensity τ κ x z))*
      gaussianSourceDensityDeriv τ κ v i x z = ∑ j,(1+Real.log (ρ z))*(-D j z) := by
    rw [ρE,hD,← Finset.sum_neg_distrib,Finset.mul_sum]
  calc
    _ = ∫ z, ∑ j,(1+Real.log (ρ z))*(-D j z) :=
      integral_congr_ae (Eventually.of_forall I)
    _ = ∑ j, ∫ z,(1+Real.log (ρ z))*(-D j z) := integral_finset_sum _ (fun j _ ↦ IF j)
    _ = _ := Finset.sum_congr rfl (fun j _ ↦ hF j)

#print axioms gaussianEntropy_source_coefficient_eq_flux_score
end
end WassersteinHarmonicMapUniqueness
