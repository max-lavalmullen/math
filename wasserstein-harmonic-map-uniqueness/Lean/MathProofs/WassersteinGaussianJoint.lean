import MathProofs.WassersteinGaussianDensity
import MathProofs.WassersteinObservationKinetic

/-! The density-defined joint law is exactly (Y,Y+N) with independent
Gaussian noise, and its flux quotient has the claimed kinetic defect. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators MeasureTheory
namespace WassersteinHarmonicMapUniqueness
noncomputable section

abbrev HeatCoord (q : ℕ) := Fin q → ℝ

def heatNoise (q : ℕ) (s : ℝ≥0) : Measure (HeatCoord q) :=
  volume.withDensity (fun n ↦ ENNReal.ofReal (gaussianHeatDensity s (0,n)))

theorem heatNoise_probability (q : ℕ) {s : ℝ≥0} (hs : s ≠ 0) :
    IsProbabilityMeasure (heatNoise q s) := by
  constructor
  rw [heatNoise, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (gaussianHeatDensity_row_integrable s (0 : HeatCoord q))
      (Eventually.of_forall (fun n ↦ gaussianHeatDensity_nonneg s (0,n))),
    gaussianHeatDensity_row_mass hs, ENNReal.ofReal_one]

theorem gaussianHeatDensity_translate (s : ℝ≥0) {q : ℕ} (y z : HeatCoord q) :
    gaussianHeatDensity s (y,z+y) = gaussianHeatDensity s (0,z) := by
  unfold gaussianHeatDensity
  apply Finset.prod_congr rfl
  intro j _
  change gaussianPDFReal (y j) (2*s) (z j + y j) = gaussianPDFReal 0 (2*s) (z j)
  rw [gaussianPDFReal_add,sub_self]

theorem gaussian_joint_independent {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsFiniteMeasure μ] :
    observationJoint (gaussianHeatObservation s hs) μ =
      (μ.prod (heatNoise q s)).map (fun p ↦ (p.1,p.2+p.1)) := by
  haveI := heatNoise_probability q hs
  have hm : Measurable (fun p : HeatCoord q × HeatCoord q ↦ (p.1,p.2+p.1)) :=
    measurable_fst.prodMk (measurable_snd.add measurable_fst)
  have hg : Measurable (fun n : HeatCoord q ↦ ENNReal.ofReal (gaussianHeatDensity s (0,n))) :=
    ((gaussianHeatDensity_measurable s q).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  ext A hA
  rw [Measure.map_apply hm hA, observationJoint, withDensity_apply _ hA,
    ← lintegral_indicator hA, ← setLIntegral_one, ← lintegral_indicator (hm hA)]
  let C : HeatCoord q × HeatCoord q → ℝ≥0∞ := A.indicator (fun p ↦ ENNReal.ofReal (gaussianHeatDensity s p))
  have hC : Measurable C := (gaussianHeatDensity_measurable s q).ennreal_ofReal.indicator hA
  let F : HeatCoord q × HeatCoord q → ℝ≥0∞ :=
    ((fun p : HeatCoord q × HeatCoord q ↦ (p.1,p.2+p.1)) ⁻¹' A).indicator (fun _ ↦ 1)
  have hF : Measurable F := measurable_const.indicator (hm hA)
  change (∫⁻ p, C p ∂(μ.prod volume)) = ∫⁻ p, F p ∂(μ.prod (heatNoise q s))
  rw [lintegral_prod _ hC.aemeasurable, lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr_ae
  refine Eventually.of_forall (fun y ↦ ?_)
  have hi : Measurable (fun n : HeatCoord q ↦ F (y,n)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ z, C (y,z)) = ∫⁻ n, F (y,n) ∂heatNoise q s
  rw [heatNoise, lintegral_withDensity_eq_lintegral_mul volume hg hi]
  calc
    (∫⁻ z, C (y,z)) = ∫⁻ n, C (y,n+y) :=
      (lintegral_add_right_eq_self (fun z ↦ C (y,z)) y).symm
    _ = _ := by
      apply lintegral_congr
      intro n
      by_cases h : (y,n+y) ∈ A <;> simp [C, F, h, Pi.mul_apply, gaussianHeatDensity_translate]

theorem gaussian_flux_conditional {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]
    {f : HeatCoord q → ℝ} (hf : Measurable f) (hi : Integrable f μ) :
    (fun p : HeatCoord q × HeatCoord q ↦ observationPredictor (gaussianHeatObservation s hs) μ f p.2)
      =ᵐ[observationJoint (gaussianHeatObservation s hs) μ]
      (observationJoint (gaussianHeatObservation s hs) μ)[(fun p : HeatCoord q × HeatCoord q ↦ f p.1) |
        MeasurableSpace.comap Prod.snd inferInstance] :=
  predictor_is_condExp _ μ hf hi (gaussianMass_positive hs μ)

theorem gaussian_kinetic_defect {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]
    {f : HeatCoord q → ℝ} (hf : Measurable f) (hi : MemLp f 2 μ) :
    (∫ y, f y ^ 2 ∂μ) -
      (∫ z, (observationFlux (gaussianHeatObservation s hs) μ f z)^2 /
        observationDensity (gaussianHeatObservation s hs) μ z) =
    ∫ p, (f p.1 - observationPredictor (gaussianHeatObservation s hs) μ f p.2)^2
      ∂observationJoint (gaussianHeatObservation s hs) μ :=
  observation_kinetic_defect _ μ hf hi (gaussianMass_positive hs μ)

#print axioms gaussian_joint_independent
#print axioms gaussian_flux_conditional
#print axioms gaussian_kinetic_defect
end
end WassersteinHarmonicMapUniqueness
