import MathProofs.WassersteinTiltedEnergyDefect
import MathProofs.WassersteinGaussianEntropyFluxComplete

/-! Integrable quantitative bounds on the truly projected Gaussian
kinetic density and the entropy mixed term on each source fiber. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussian_predictor_sq_le {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ] {v : HeatCoord q → ℝ}
    (mv : Measurable v) (iv : MemLp v 2 μ) :
    (∫ z, (observationPredictor (gaussianHeatObservation s hs) μ v z)^2 ∂actualHeatLaw hs μ) ≤
      ∫ y, v y^2 ∂μ := by
  let K := gaussianHeatObservation (q:=q) s hs
  let P := observationPredictor K μ v
  have J := gaussian_kinetic_defect hs μ mv iv
  have zero : 0 ≤ ∫ p, (v p.1-P p.2)^2 ∂gaussianObsJoint hs μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have E (z : HeatCoord q) : actualHeatDensity hs μ z*(P z)^2 =
      (observationFlux K μ v z)^2/observationDensity K μ z := by
    have hP : 0 < observationDensity K μ z := gaussianMass_positive hs μ z
    change observationDensity K μ z*(observationFlux K μ v z/observationDensity K μ z)^2 = _
    field_simp [hP.ne']
    ring
  rw [actualHeatLaw_integral]
  change (∫ z, actualHeatDensity hs μ z*(P z)^2) ≤ _
  simp_rw [E]
  change _ - (∫ z, (observationFlux K μ v z)^2/observationDensity K μ z) =
    ∫ p, (v p.1-P p.2)^2 ∂gaussianObsJoint hs μ at J
  linarith

theorem gaussian_tilted_sq_le {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ] {v : HeatCoord q → ℝ}
    (mv : Measurable v) (iv : MemLp v 2 μ)
    (j : Fin q) (ij : MemLp (fun y : HeatCoord q ↦ y j) 2 μ) (a : ℝ) :
    let W (z : HeatCoord q) := observationPredictor (gaussianHeatObservation s hs) μ v z -
      a*gaussianObservedScore hs μ j z
    MemLp W 2 (actualHeatLaw hs μ) ∧
      (∫ z, W z^2 ∂actualHeatLaw hs μ) ≤ 2*(∫ y, v y^2 ∂μ)+2*a^2*((2*(s:ℝ))⁻¹) := by
  intro W
  let η := actualHeatLaw hs μ
  let P := observationPredictor (gaussianHeatObservation s hs) μ v
  let S := gaussianObservedScore hs μ j
  have p := observation_predictor_memLp_prob hs μ mv iv
  have t := gaussian_observed_score_memLp_prob hs μ j ij
  have w : MemLp W 2 η := p.sub (t.const_mul a)
  have Iw : Integrable (fun z ↦ W z^2) η := (memLp_two_iff_integrable_sq w.aestronglyMeasurable).mp w
  have Ip : Integrable (fun z ↦ P z^2) η := (memLp_two_iff_integrable_sq p.aestronglyMeasurable).mp p
  have Is : Integrable (fun z ↦ S z^2) η := (memLp_two_iff_integrable_sq t.aestronglyMeasurable).mp t
  have D : (∫ z, S z^2 ∂η) ≤ (2*(s:ℝ))⁻¹ := by
    change (∫ z, S z^2 ∂actualHeatLaw hs μ) ≤ _
    rw [actualHeatLaw_integral]
    exact gaussian_fisher_coordinate hs μ j ij
  have H := integral_mono Iw ((Ip.const_mul 2).add (Is.const_mul (2*a^2))) (fun z ↦ by
    change (P z-a*S z)^2 ≤ 2*P z^2+(2*a^2)*S z^2
    nlinarith [sq_nonneg (P z+a*S z)])
  change (∫ z, W z^2 ∂η) ≤ (∫ z, 2*P z^2+(2*a^2)*S z^2 ∂η) at H
  have E : (∫ z, 2*P z^2+(2*a^2)*S z^2 ∂η) =
      2*(∫ z, P z^2 ∂η)+(2*a^2)*(∫ z, S z^2 ∂η) := by
    calc
      _ = (∫ z, 2*P z^2 ∂η)+(∫ z, (2*a^2)*S z^2 ∂η) :=
        integral_add (Ip.const_mul 2) (Is.const_mul (2*a^2))
      _ = _ := by rw [integral_const_mul,integral_const_mul]
  rw [E] at H
  exact ⟨w,H.trans (add_le_add (mul_le_mul_of_nonneg_left (gaussian_predictor_sq_le hs μ mv iv) (by norm_num))
    (mul_le_mul_of_nonneg_left D (by positivity)))⟩

theorem gaussian_entropy_mixed_abs_le {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ] {v : HeatCoord q → HeatCoord q}
    (j : Fin q) (mv : Measurable (fun y ↦ v y j)) (iv : MemLp (fun y ↦ v y j) 2 μ)
    (ij : MemLp (fun y : HeatCoord q ↦ y j) 2 μ) (a : ℝ) :
    |a*(∫ z, gaussianObservedScore hs μ j z*gaussianEffectiveFlux hs μ v a z j)| ≤
      (∫ y, (v y j)^2 ∂μ)+(3/2:ℝ)*a^2*((2*(s:ℝ))⁻¹) := by
  let η := actualHeatLaw hs μ
  let P := observationPredictor (gaussianHeatObservation s hs) μ (fun y ↦ v y j)
  let S := gaussianObservedScore hs μ j
  let W (z : HeatCoord q) := P z-a*S z
  obtain ⟨w,Hw⟩ := gaussian_tilted_sq_le hs μ mv iv j ij a
  have ts := gaussian_observed_score_memLp_prob hs μ j ij
  have Iw : Integrable (fun z ↦ W z^2) η := (memLp_two_iff_integrable_sq w.aestronglyMeasurable).mp w
  have Is : Integrable (fun z ↦ S z^2) η := (memLp_two_iff_integrable_sq ts.aestronglyMeasurable).mp ts
  have D : (∫ z, S z^2 ∂η) ≤ (2*(s:ℝ))⁻¹ := by
    change (∫ z, S z^2 ∂actualHeatLaw hs μ) ≤ _
    rw [actualHeatLaw_integral]
    exact gaussian_fisher_coordinate hs μ j ij
  have EJ (z : HeatCoord q) : actualHeatDensity hs μ z*W z = gaussianEffectiveFlux hs μ v a z j :=
    gaussian_affine_flux_rewrite hs μ _ j (ij.integrable (by norm_num)) a z
  have E : (∫ z, S z*gaussianEffectiveFlux hs μ v a z j) = ∫ z, W z*S z ∂η := by
    change _ = ∫ z, W z*S z ∂actualHeatLaw hs μ
    rw [actualHeatLaw_integral]
    apply integral_congr_ae
    exact Eventually.of_forall fun z ↦ by
      change S z*gaussianEffectiveFlux hs μ v a z j = actualHeatDensity hs μ z*(W z*S z)
      rw [← EJ]
      ring
  rw [E,← integral_const_mul]
  have B (z : HeatCoord q) : |a*(W z*S z)| ≤ W z^2/2+(a^2/2)*S z^2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (W z+a*S z),sq_nonneg (W z-a*S z)]
  have H := norm_integral_le_of_norm_le ((Iw.div_const 2).add (Is.const_mul (a^2/2)))
    (f:=fun z ↦ a*(W z*S z)) (Eventually.of_forall fun z ↦ by simpa only [Real.norm_eq_abs] using B z)
  change ‖(∫ z, a*(W z*S z) ∂η)‖ ≤ (∫ z, W z^2/2+a^2/2*S z^2 ∂η) at H
  have EE : (∫ z, W z^2/2+a^2/2*S z^2 ∂η) =
      (∫ z, W z^2 ∂η)/2+(a^2/2)*(∫ z, S z^2 ∂η) := by
    calc
      _ = (∫ z, W z^2/2 ∂η)+(∫ z, a^2/2*S z^2 ∂η) :=
        integral_add (Iw.div_const 2) (Is.const_mul (a^2/2))
      _ = _ := by rw [integral_div,integral_const_mul]
  rw [Real.norm_eq_abs,EE] at H
  have H2 := mul_le_mul_of_nonneg_left D (show 0 ≤ a^2/2 by positivity)
  exact H.trans (by linarith [Hw,H2])

#print axioms gaussian_tilted_sq_le
#print axioms gaussian_entropy_mixed_abs_le
end
end WassersteinHarmonicMapUniqueness
