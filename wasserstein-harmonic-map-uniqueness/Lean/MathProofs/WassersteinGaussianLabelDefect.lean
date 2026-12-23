import MathProofs.WassersteinGaussianLabelFiber
import MathProofs.WassersteinGaussianPosteriorDisintegration
import MathProofs.WassersteinTiltedEnergyDefect

/-! Integrate the true conditional label covariance against the heated
mass, bounding its squared L² norm by one quarter of the kinetic defect. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def gaussianLabelCovariance {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ] (h v : HeatCoord q → ℝ)
    (z : HeatCoord q) : ℝ :=
  ∫ y, (h y-observationPredictor (gaussianHeatObservation s hs) μ h z)*
       (v y-observationPredictor (gaussianHeatObservation s hs) μ v z) ∂gaussianPosteriorLaw hs μ z

theorem gaussianLabelCovariance_kinetic_defect {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]
    {h v : HeatCoord q → ℝ} (mh : Measurable h) (hb : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (mv : Measurable v) (hv : MemLp v 2 μ) :
    Integrable (fun z ↦ observationDensity (gaussianHeatObservation s hs) μ z*
      (gaussianLabelCovariance hs μ h v z)^2) volume ∧
    (∫ z, observationDensity (gaussianHeatObservation s hs) μ z*
      (gaussianLabelCovariance hs μ h v z)^2) ≤
     (1/4:ℝ)*((∫ y,v y ^ 2 ∂μ)-(∫ z,(observationFlux (gaussianHeatObservation s hs) μ v z)^2 /
        observationDensity (gaussianHeatObservation s hs) μ z)) := by
  let X := HeatCoord q
  let k := gaussianHeatObservation (q:=q) s hs
  let ρ := observationDensity k μ
  let H := observationPredictor k μ h
  let V := observationPredictor k μ v
  let A (p : X × X) := (v p.1-V p.2)^2
  let B (p : X × X) := (h p.1-H p.2)*(v p.1-V p.2)
  let J := gaussianObsJoint hs μ
  let C := gaussianLabelCovariance hs μ h v
  let T (z : X) := ∫ y,A (y,z) ∂gaussianPosteriorLaw hs μ z
  have AV : MemLp (fun p : X × X ↦ v p.1-V p.2) 2 J :=
    (hv.comp_measurePreserving ⟨measurable_fst,observationJoint_fst k μ⟩).sub
      ((observation_predictor_memLp_prob hs μ mv hv).comp_measurePreserving
        ⟨measurable_snd,rfl⟩)
  have IA : Integrable A J := (memLp_two_iff_integrable_sq AV.aestronglyMeasurable).mp AV
  have joint := (integrable_observationJoint_iff k μ A).mp IA
  have iT : Integrable (fun z ↦ ρ z*T z) volume := by
    apply joint.integral_prod_right.congr
    exact Eventually.of_forall fun z ↦
      (gaussianPosterior_density_mul_integral hs μ z (fun y ↦ A (y,z))).symm
  have mB : Measurable B :=
    ((mh.comp measurable_fst).sub ((observation_predictor_measurable k μ mh).comp measurable_snd)).mul
      ((mv.comp measurable_fst).sub ((observation_predictor_measurable k μ mv).comp measurable_snd))
  have mC : Measurable C := by
    have G : Measurable (fun z : X ↦ ∫ y, k.dens (y,z)*B (y,z) ∂μ) :=
      (k.measurable_dens.mul mB).stronglyMeasurable.integral_prod_left'.measurable
    have W : C = (fun z ↦ (∫ y,k.dens (y,z)*B (y,z) ∂μ)/ρ z) :=
      funext fun z ↦ gaussianPosteriorLaw_integral hs μ z (fun y ↦ B (y,z))
    rw [W]
    exact G.div (observation_density_measurable k μ)
  have hbd (z : X) : ρ z*(C z)^2 ≤ (1/4:ℝ)*(ρ z*T z) := by
    have G := mul_le_mul_of_nonneg_left (gaussianPosterior_label_covariance_le hs μ z mh hb mv hv)
      (gaussianMass_positive hs μ z).le
    change ρ z*(C z)^2 ≤ ρ z*((1/4:ℝ)*T z) at G
    exact G.trans_eq (by ring)
  have iC : Integrable (fun z ↦ ρ z*(C z)^2) volume := by
    apply (iT.const_mul (1/4:ℝ)).mono'
      ((observation_density_measurable k μ).mul (mC.pow_const 2)).aestronglyMeasurable
    refine Eventually.of_forall fun z ↦ ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (gaussianMass_positive hs μ z).le (sq_nonneg _))]
    exact hbd z
  refine ⟨iC,?_⟩
  have out := integral_mono_ae iC (iT.const_mul (1/4:ℝ)) (Eventually.of_forall hbd)
  change (∫ z, ρ z*(C z)^2) ≤ ∫ z,(1/4:ℝ)*(ρ z*T z) at out
  rw [integral_const_mul,← gaussianPosterior_disintegration hs μ A IA,
    ← observation_kinetic_defect k μ mv hv (gaussianMass_positive hs μ)] at out
  exact out

#print axioms gaussianLabelCovariance_kinetic_defect
end
end WassersteinHarmonicMapUniqueness
