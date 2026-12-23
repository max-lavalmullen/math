import MathProofs.WassersteinGaussianActualLabelCovariance
import MathProofs.WassersteinLabelPairingCauchy

/-! Exact source slope estimate for the heat-renormalized label. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem finite_sq_sum_le_of_coordinate_estimates {ι : Type*} [Fintype ι]
    {u D K : ι → ℝ} (d : ∀ j, 0 ≤ D j) (k : ∀ j, 0 ≤ K j)
    (h : ∀ j, (u j)^2 ≤ D j*K j) :
    (∑ j,u j)^2 ≤ (∑ j,D j)*(∑ j,K j) := by
  have b : ∀ j, |u j| ≤ Real.sqrt (D j)*Real.sqrt (K j) := by
    intro j
    rw [← Real.sqrt_mul (d j)]
    exact Real.le_sqrt_of_sq_le (by simpa [sq_abs] using h j)
  have R := (Finset.abs_sum_le_sum_abs u Finset.univ).trans
    ((Finset.sum_le_sum fun j _ ↦ b j).trans (Real.sum_sqrt_mul_sqrt_le Finset.univ d k))
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun j _ ↦ d j)] at R
  have H := mul_le_mul R R (abs_nonneg _) (Real.sqrt_nonneg _)
  rwa [← sq, sq_abs, ← sq, Real.sq_sqrt (mul_nonneg
    (Finset.sum_nonneg fun j _ ↦ d j) (Finset.sum_nonneg fun j _ ↦ k j))] at H

theorem gaussianActualLabel_sourceSlope_sq {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ ν : Measure (HeatCoord q)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {v : Fin q → HeatCoord q → ℝ} (mv : ∀ j, Measurable (v j))
    (iv : ∀ j, Integrable (v j) μ) (ivM : ∀ j, MemLp (v j) 2 (equalMixture μ ν))
    {R : ℝ} (hu : ∀ᵐ y ∂equalMixture μ ν, heatNormSq y ≤ R) :
    let k := gaussianHeatObservation (q:=q) s hs
    let M := equalMixture μ ν
    let l := mixtureLabel μ ν
    let ρ := observationDensity k M
    let h := observationPredictor k M l
    let H (j : Fin q) (z : HeatCoord q) := deriv (fun t ↦ h (Function.update z j t)) (z j)
    let c (j : Fin q) (z : HeatCoord q) :=
      (1/2:ℝ)*observationFlux k μ (v j) z - h z*observationFlux k M (v j) z
    let D (j : Fin q) := ∫ z,ρ z*(H j z)^2
    let K (j : Fin q) := (∫ y,v j y^2 ∂M) - (∫ z,(observationFlux k M (v j) z)^2/ρ z)
    (2*(∑ j,∫ z,H j z*c j z))^2 ≤ (∑ j,D j)*(∑ j,K j) := by
  intro k M l ρ h H c D K
  letI : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (equalMixture μ ν))
  have mρ : Measurable ρ := observation_density_measurable k M
  have mp : Measurable (observationDensity k μ) := observation_density_measurable k μ
  have mL : Measurable l := measurable_mixtureLabel μ ν
  have mh : Measurable h := observation_predictor_measurable k M mL
  have pr : ∀ z, 0 < ρ z := gaussianMass_positive hs M
  have mc (j : Fin q) : Measurable (c j) :=
    ((observation_flux_measurable k μ (mv j)).const_mul (1/2:ℝ)).sub
      (mh.mul (observation_flux_measurable k M (mv j)))
  let J (σ : Measure (HeatCoord q)) (j : Fin q) (z : HeatCoord q) :=
    ∫ y, -(z j-y j)/(2*(s:ℝ))*gaussianHeatDensity s (y,z) ∂σ
  have mJ (σ : Measure (HeatCoord q)) [IsFiniteMeasure σ] (j : Fin q) : Measurable (J σ j) := by
    have A : Measurable (fun yz : HeatCoord q × HeatCoord q ↦
        -(yz.2 j-yz.1 j)/(2*(s:ℝ))*gaussianHeatDensity s yz) :=
      (((((measurable_pi_apply j).comp measurable_snd).sub
        ((measurable_pi_apply j).comp measurable_fst)).neg).div_const _).mul
        (gaussianHeatDensity_measurable s q)
    exact A.stronglyMeasurable.integral_prod_left'.measurable
  have Heq (j : Fin q) (z : HeatCoord q) : H j z =
      ((1/2:ℝ)*J μ j z*ρ z-(1/2:ℝ)*observationDensity k μ z*J M j z)/(ρ z)^2 := by
    have A := (gaussian_convolution_hasDerivAt_target hs μ z j).const_mul (1/2:ℝ)
    have B := gaussian_convolution_hasDerivAt_target hs M z j
    have Q := A.div B (by rw [Function.update_eq_self]; exact (pr z).ne')
    rw [Function.update_eq_self] at Q
    have pe (y : HeatCoord q) : h y = (1/2:ℝ)*observationDensity k μ y/ρ y :=
      gaussianActualLabel_posterior hs μ ν y
    simp only [H,pe]
    exact Q.deriv
  have mH (j : Fin q) : Measurable (H j) := by
    rw [show H j = _ from funext (Heq j)]
    exact ((((mJ μ j).const_mul (1/2:ℝ)).mul mρ).sub
      ((mp.const_mul (1/2:ℝ)).mul (mJ M j))).div (mρ.pow_const 2)
  have iρ : Integrable ρ volume := by
    have P := observation_density_times_latent_integrable k M
      (f:=fun _ ↦ (1:ℝ)) measurable_const (integrable_const _)
    simpa only [mul_one,ρ,observationDensity] using P.integral_prod_right
  have iH (j : Fin q) : Integrable (fun z ↦ ρ z*(H j z)^2) volume := by
    let C := Real.sqrt R / (s:ℝ)
    refine (iρ.mul_const (C^2)).mono' (mρ.mul ((mH j).pow_const 2)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pr z).le (sq_nonneg _))]
      apply mul_le_mul_of_nonneg_left _ (pr z).le
      have B : |H j z| ≤ C :=
        gaussian_label_posterior_gradient_bounded hs M mL (mixtureLabel_bounds μ ν) hu j z
      have E := mul_le_mul B B (abs_nonneg _) ((abs_nonneg _).trans B)
      simpa only [← sq, sq_abs] using E
  have C (j : Fin q) := gaussianActualLabel_flux_commutator_bound hs μ ν (mv j) (iv j) (ivM j)
  have bn (j : Fin q) : (∫ z,(c j z)^2/ρ z) ≤ K j/4 := by
    linarith only [(C j).2]
  have kn (j : Fin q) : 0 ≤ K j := by
    have E : 0 ≤ ∫ z,(c j z)^2/ρ z :=
      integral_nonneg fun z ↦ div_nonneg (sq_nonneg _) (pr z).le
    linarith only [E,bn j]
  have dn (j : Fin q) : 0 ≤ D j :=
    integral_nonneg fun z ↦ mul_nonneg (pr z).le (sq_nonneg _)
  rw [Finset.mul_sum]
  exact finite_sq_sum_le_of_coordinate_estimates dn kn (fun j ↦
    label_pairing_from_defect mρ (mc j) (mH j) pr (C j).1 (iH j) (bn j))

#print axioms finite_sq_sum_le_of_coordinate_estimates
#print axioms gaussianActualLabel_sourceSlope_sq
end
end WassersteinHarmonicMapUniqueness
