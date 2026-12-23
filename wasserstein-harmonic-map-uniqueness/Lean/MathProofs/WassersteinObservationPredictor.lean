import MathProofs.WassersteinDensityObservation

/-! The quotient of the actual observed flux density by the marginal
density is the conditional expectation given the observed coordinate. -/
open MeasureTheory Set Filter
open scoped ENNReal MeasureTheory
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
variable {ν : Measure Z} (k : ObservationDensity (Y := Y) ν)
variable (μ : Measure Y) [IsFiniteMeasure μ] [SigmaFinite ν]

theorem observedFlux_setIntegral {f : Y → ℝ} (hf : Measurable f) (hi : Integrable f μ)
    {A : Set Z} (hA : MeasurableSet A) :
    (∫ p in Prod.snd ⁻¹' A, f p.1 ∂observationJoint k μ) =
      ∫ z in A, observationFlux k μ f z ∂ν := by
  rw [← integral_indicator (measurable_snd hA), ← integral_indicator hA,
    integral_observationJoint]
  have hFi : Integrable (fun p : Y × Z ↦ k.dens p * f p.1) (μ.prod ν) :=
    observation_density_times_latent_integrable k μ hf hi
  have hG : (fun p : Y × Z ↦ k.dens p * (Prod.snd ⁻¹' A).indicator (fun p ↦ f p.1) p) =
      (Prod.snd ⁻¹' A).indicator (fun p ↦ k.dens p * f p.1) := by
    funext p; by_cases h : p.2 ∈ A <;> simp [h]
  rw [hG, integral_prod_symm _ (hFi.indicator (measurable_snd hA))]
  apply integral_congr_ae
  exact Eventually.of_forall (fun z ↦ by
    by_cases h : z ∈ A
    · simp [h, observationFlux]
    · simp [h])

theorem density_nonnegative (z : Z) : 0 ≤ observationDensity k μ z :=
  integral_nonneg (fun y ↦ k.nonneg_dens (y,z))

theorem density_mul_predictor {f : Y → ℝ} (ρpos : ∀ z, 0 < observationDensity k μ z) (z : Z) :
    observationDensity k μ z * observationPredictor k μ f z = observationFlux k μ f z := by
  simp [observationPredictor, (ρpos z).ne', mul_div_cancel₀, mul_comm]

theorem observedPredictor_integrable {f : Y → ℝ} (hf : Measurable f) (hi : Integrable f μ)
    (ρpos : ∀ z, 0 < observationDensity k μ z) :
    Integrable (observationPredictor k μ f) ((observationJoint k μ).map Prod.snd) := by
  rw [observationJoint_snd]
  apply (integrable_withDensity_iff_integrable_smul' (μ := ν)
    (observation_density_measurable k μ).ennreal_ofReal
    (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))).mpr
  simpa only [ENNReal.toReal_ofReal (density_nonnegative k μ _), smul_eq_mul,
    density_mul_predictor k μ ρpos] using
    (observation_density_times_latent_integrable k μ hf hi).integral_prod_right

theorem observedPredictor_setIntegral {f : Y → ℝ} (hf : Measurable f)
    (ρpos : ∀ z, 0 < observationDensity k μ z) {A : Set Z} (hA : MeasurableSet A) :
    (∫ p in Prod.snd ⁻¹' A, observationPredictor k μ f p.2 ∂observationJoint k μ) =
      ∫ z in A, observationFlux k μ f z ∂ν := by
  rw [← setIntegral_map hA (observation_predictor_measurable k μ hf).aestronglyMeasurable
    measurable_snd.aemeasurable, observationJoint_snd, ← integral_indicator hA,
    integral_withDensity_eq_integral_toReal_smul
      (observation_density_measurable k μ).ennreal_ofReal
      (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)), ← integral_indicator hA]
  apply integral_congr_ae
  exact Eventually.of_forall (fun z ↦ by
    by_cases h : z ∈ A
    · simpa only [indicator_of_mem h, ENNReal.toReal_ofReal (density_nonnegative k μ z),
        smul_eq_mul] using density_mul_predictor k μ ρpos (f := f) z
    · simp [h])

theorem predictor_is_condExp {f : Y → ℝ} (hf : Measurable f) (hi : Integrable f μ)
    (ρpos : ∀ z, 0 < observationDensity k μ z) :
    (fun p : Y × Z ↦ observationPredictor k μ f p.2) =ᵐ[observationJoint k μ]
      (observationJoint k μ)[(fun p : Y × Z ↦ f p.1) | MeasurableSpace.comap Prod.snd ‹MeasurableSpace Z›] := by
  let m : MeasurableSpace (Y × Z) := MeasurableSpace.comap Prod.snd ‹MeasurableSpace Z›
  have hm : m ≤ Prod.instMeasurableSpace := measurable_snd.comap_le
  have hp := observation_predictor_measurable k μ hf
  have hprod : Integrable (fun p : Y × Z ↦ observationPredictor k μ f p.2)
      (observationJoint k μ) :=
    (integrable_map_measure hp.aestronglyMeasurable measurable_snd.aemeasurable).mp
      (observedPredictor_integrable k μ hf hi ρpos)
  have hfprod : Integrable (fun p : Y × Z ↦ f p.1) (observationJoint k μ) := by
    apply (integrable_observationJoint_iff k μ _).mpr
    exact observation_density_times_latent_integrable k μ hf hi
  have hS : @Measurable (Y × Z) ℝ m _ (fun p ↦ observationPredictor k μ f p.2) :=
    hp.comp (show @Measurable (Y × Z) Z m _ Prod.snd from Measurable.of_comap_le le_rfl)
  apply ae_eq_condExp_of_forall_setIntegral_eq hm hfprod (fun _ _ _ ↦ hprod.integrableOn) _ hS.aestronglyMeasurable
  intro S hS _
  obtain ⟨A,hA,rfl⟩ := hS
  exact (observedPredictor_setIntegral k μ hf ρpos hA).trans
    (observedFlux_setIntegral k μ hf hi hA).symm

#print axioms predictor_is_condExp
end
end WassersteinHarmonicMapUniqueness
