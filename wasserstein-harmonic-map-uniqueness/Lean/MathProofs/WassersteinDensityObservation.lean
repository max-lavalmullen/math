import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Density-based observation of a finite latent law. The observation
kernel is given as an actual, jointly measurable normalized density. -/
open MeasureTheory Set Filter
open scoped ENNReal MeasureTheory
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

structure ObservationDensity (ν : Measure Z) where
  dens : Y × Z → ℝ
  measurable_dens : Measurable dens
  nonneg_dens : ∀ p, 0 ≤ dens p
  integrable_row : ∀ y, Integrable (fun z ↦ dens (y,z)) ν
  row_mass : ∀ y, (∫ z, dens (y,z) ∂ν) = 1

variable {ν : Measure Z} (k : ObservationDensity (Y := Y) ν)
variable (μ : Measure Y) [IsFiniteMeasure μ] [SigmaFinite ν]

def observationJoint : Measure (Y × Z) :=
  (μ.prod ν).withDensity (fun p ↦ ENNReal.ofReal (k.dens p))

def observationDensity (z : Z) : ℝ := ∫ y, k.dens (y,z) ∂μ

def observationFlux (f : Y → ℝ) (z : Z) : ℝ :=
  ∫ y, k.dens (y,z) * f y ∂μ

def observationPredictor (f : Y → ℝ) (z : Z) : ℝ :=
  observationFlux k μ f z / observationDensity k μ z

theorem integral_observationJoint (g : Y × Z → ℝ) :
    (∫ p, g p ∂observationJoint k μ) = ∫ p, k.dens p * g p ∂(μ.prod ν) := by
  unfold observationJoint
  rw [integral_withDensity_eq_integral_toReal_smul k.measurable_dens.ennreal_ofReal
    (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (k.nonneg_dens _)]

theorem integrable_observationJoint_iff (g : Y × Z → ℝ) :
    Integrable g (observationJoint k μ) ↔ Integrable (fun p ↦ k.dens p * g p) (μ.prod ν) := by
  unfold observationJoint
  simpa only [smul_eq_mul, ENNReal.toReal_ofReal (k.nonneg_dens _)] using
    (integrable_withDensity_iff_integrable_smul' (μ := μ.prod ν)
      k.measurable_dens.ennreal_ofReal (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)) (g := g))

theorem observation_density_times_latent_integrable {f : Y → ℝ} (hf : Measurable f)
    (hi : Integrable f μ) : Integrable (fun p : Y × Z ↦ k.dens p * f p.1) (μ.prod ν) := by
  have hm : Measurable (fun p : Y × Z ↦ k.dens p * f p.1) :=
    k.measurable_dens.mul (hf.comp measurable_fst)
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · exact Eventually.of_forall (fun y ↦ (k.integrable_row y).mul_const (f y))
  · have H (y : Y) : (∫ z, ‖k.dens (y,z) * f y‖ ∂ν) = ‖f y‖ := by
      simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (k.nonneg_dens _)]
      rw [integral_mul_const,k.row_mass,one_mul]
    simpa only [H] using hi.norm

theorem observationJoint_fst : (observationJoint k μ).map Prod.fst = μ := by
  ext A hA
  rw [Measure.map_apply measurable_fst hA, observationJoint,
    withDensity_apply _ (measurable_fst hA), ← lintegral_indicator (measurable_fst hA)]
  let F : Y × Z → ℝ≥0∞ := (Prod.fst ⁻¹' A).indicator (fun p ↦ ENNReal.ofReal (k.dens p))
  have hF : Measurable F := k.measurable_dens.ennreal_ofReal.indicator (measurable_fst hA)
  change (∫⁻ p, F p ∂(μ.prod ν)) = μ A
  rw [lintegral_prod _ hF.aemeasurable]
  have hh (y : Y) : (∫⁻ z, F (y,z) ∂ν) = A.indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
    by_cases h : y ∈ A
    · simp only [F, indicator_of_mem (show (y, _) ∈ Prod.fst ⁻¹' A from h), indicator_of_mem h]
      rw [← ofReal_integral_eq_lintegral_ofReal (k.integrable_row y)
        (Eventually.of_forall fun z ↦ k.nonneg_dens (y,z)),k.row_mass,ENNReal.ofReal_one]
    · simp only [F, indicator_of_notMem (show (y, _) ∉ Prod.fst ⁻¹' A from h),
        indicator_of_notMem h, lintegral_zero]
  simp only [hh,lintegral_indicator hA,setLIntegral_one]

instance observationJoint_finite : IsFiniteMeasure (observationJoint k μ) := by
  constructor
  have h : (observationJoint k μ).map Prod.fst univ = μ univ :=
    congrArg (fun M : Measure Y ↦ M univ) (observationJoint_fst k μ)
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h
  rw [h]
  exact measure_lt_top _ _

theorem observation_density_measurable : Measurable (observationDensity k μ) :=
  k.measurable_dens.stronglyMeasurable.integral_prod_left'.measurable

theorem observation_flux_measurable {f : Y → ℝ} (hf : Measurable f) :
    Measurable (observationFlux k μ f) :=
  (k.measurable_dens.mul (hf.comp measurable_fst)).stronglyMeasurable.integral_prod_left'.measurable

theorem observation_predictor_measurable {f : Y → ℝ} (hf : Measurable f) :
    Measurable (observationPredictor k μ f) :=
  (observation_flux_measurable k μ hf).div (observation_density_measurable k μ)

theorem observationJoint_snd : (observationJoint k μ).map Prod.snd =
    ν.withDensity (fun z ↦ ENNReal.ofReal (observationDensity k μ z)) := by
  have ht : Integrable k.dens (μ.prod ν) := by
    simpa only [mul_one] using observation_density_times_latent_integrable k μ measurable_const
      (integrable_const (1 : ℝ))
  have hc := ht.prod_left_ae
  ext A hA
  rw [Measure.map_apply measurable_snd hA, observationJoint, withDensity_apply _ (measurable_snd hA),
    withDensity_apply _ hA, ← lintegral_indicator (measurable_snd hA), ← lintegral_indicator hA]
  let F : Y × Z → ℝ≥0∞ := (Prod.snd ⁻¹' A).indicator (fun p ↦ ENNReal.ofReal (k.dens p))
  have hF : Measurable F := k.measurable_dens.ennreal_ofReal.indicator (measurable_snd hA)
  change (∫⁻ p, F p ∂(μ.prod ν)) = _
  rw [lintegral_prod_symm _ hF.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hc] with z hz
  by_cases h : z ∈ A
  · simp only [F, indicator_of_mem (show (_, z) ∈ Prod.snd ⁻¹' A from h), indicator_of_mem h]
    exact (ofReal_integral_eq_lintegral_ofReal hz
      (Eventually.of_forall fun y ↦ k.nonneg_dens (y,z))).symm
  · simp only [F, indicator_of_notMem (show (_, z) ∉ Prod.snd ⁻¹' A from h),
      indicator_of_notMem h, lintegral_zero]

#print axioms observationJoint_fst
#print axioms observationJoint_snd
end
end WassersteinHarmonicMapUniqueness
