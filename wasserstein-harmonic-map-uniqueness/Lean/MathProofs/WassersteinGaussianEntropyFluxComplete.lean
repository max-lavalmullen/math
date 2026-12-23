import MathProofs.WassersteinGaussianEffectiveFluxTail

/-! Discharge all unbounded-target integrability conditions in the
actual Boltzmann-entropy flux identity at positive heat time. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem integrable_mul_polynomial_gaussian {q : ℕ} {f g : HeatCoord q → ℝ}
    (mf : Measurable f) (mg : Measurable g) {A C c : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hc : 0 < c) (hf : ∀ z, |f z| ≤ A*(1+heatNormSq z))
    (hg : ∀ z, |g z| ≤ C*((1+heatNormSq z)*Real.exp (-c*heatNormSq z))) :
    Integrable (fun z ↦ f z*g z) volume := by
  refine ((gaussian_polynomial_integrable hc 2).const_mul (A*C)).mono'
    (mf.mul mg).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  have hS : 0 ≤ heatNormSq z := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  change |f z*g z| ≤ A*C*((1+heatNormSq z)^2*Real.exp (-c*heatNormSq z))
  rw [abs_mul]
  exact (mul_le_mul (hf z) (hg z) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem gaussian_entropy_flux_integrable {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]
    {v : HeatCoord q → HeatCoord q} (j : Fin q)
    (mv : Measurable (fun y ↦ v y j)) (iv : Integrable (fun y ↦ v y j) μ)
    (a : ℝ) {R : ℝ} (hR : 0 ≤ R) (hu : ∀ᵐ y ∂μ, heatNormSq y ≤ R) :
    let ρ := observationDensity (gaussianHeatObservation s hs) μ
    let J (z : HeatCoord q) := gaussianEffectiveFlux hs μ v a z j
    let D (z : HeatCoord q) := deriv (fun t ↦ J (Function.update z j t)) (z j)
    Integrable (fun z ↦ (1+Real.log (ρ z))*(-D z)) volume ∧
    Integrable (fun z ↦ gaussianObservedScore hs μ j z*J z) volume ∧
    Integrable (fun z ↦ (1+Real.log (ρ z))*J z) volume := by
  intro ρ J D
  obtain ⟨mJ,mD,K,c,hK,hc,B⟩ := gaussian_effective_flux_jet_tail hs μ j mv iv a hR hu
  obtain ⟨L,hL,H⟩ := gaussianEntropyMultiplier_tail hs μ hR hu
  have mρ : Measurable ρ := observation_density_measurable _ μ
  have ml : Measurable (fun z ↦ 1+Real.log (ρ z)) := mρ.log.const_add 1
  have ms := gaussianObservedScore_measurable hs μ j
  exact ⟨integrable_mul_polynomial_gaussian ml mD.neg hL hK hc
    (fun z ↦ (H z j).1) (fun z ↦ by rw [abs_neg]; exact (B z).2),
    integrable_mul_polynomial_gaussian ms mJ hL hK hc (fun z ↦ (H z j).2) (fun z ↦ (B z).1),
    integrable_mul_polynomial_gaussian ml mJ hL hK hc (fun z ↦ (H z j).1) (fun z ↦ (B z).1)⟩

theorem gaussianEntropy_source_coefficient_eq_flux_score_compact {d q : ℕ}
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ]
    {v : Fin d → Phase d q → Coord q} {τ : Coord d → ℝ}
    (i : Fin d) (x : Coord d) (hτ : 0 < τ x)
    (mV : ∀ j : Fin q, Measurable (fun y ↦ v i (x,y) j))
    (iV : ∀ j : Fin q, Integrable (fun y ↦ v i (x,y) j) (κ x))
    {R : ℝ} (hR : 0 ≤ R) (hu : ∀ᵐ y ∂κ x, heatNormSq y ≤ R) :
    let s := Real.toNNReal (τ x)
    let hs : s ≠ 0 := (Real.toNNReal_pos.mpr hτ).ne'
    let a := fderiv ℝ τ x (Pi.single i 1)
    let J (j : Fin q) (z : Coord q) := gaussianEffectiveFlux hs (κ x) (fun y ↦ v i (x,y)) a z j
    (∫ z, (1+Real.log (gaussianSourceDensity τ κ x z))*gaussianSourceDensityDeriv τ κ v i x z) =
      ∑ j, ∫ z, gaussianObservedScore hs (κ x) j z*J j z := by
  intro s hs a J
  have iY (j : Fin q) : Integrable (fun y : Coord q ↦ y j) (κ x) := by
    apply (integrable_const (Real.sqrt R)).mono' (measurable_pi_apply j).aestronglyMeasurable
    filter_upwards [hu] with y hy
    have h : (y j)^2 ≤ R := (Finset.single_le_sum (fun k _ ↦ sq_nonneg (y k))
      (Finset.mem_univ j)).trans hy
    simpa only [Real.norm_eq_abs,Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt h
  have H := gaussianEntropy_source_coefficient_eq_flux_score i x hτ mV iV iY
  have I (j : Fin q) := gaussian_entropy_flux_integrable hs (κ x) j (mV j) (iV j) a hR hu
  exact H (fun j ↦ (I j).1) (fun j ↦ (I j).2.1) (fun j ↦ (I j).2.2)

#print axioms gaussian_entropy_flux_integrable
#print axioms gaussianEntropy_source_coefficient_eq_flux_score_compact
end
end WassersteinHarmonicMapUniqueness
