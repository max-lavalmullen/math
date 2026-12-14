import MathProofs.WassersteinHeatSliceScore
import MathProofs.WassersteinObservationKinetic

/-! Exact identification of the conditional latent heat drift. This is a
fiberwise identity for the true joint Gaussian and its observed target. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem observed_affine_heat_flux_condExp {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]
    {v : HeatCoord q → ℝ} (hv : Measurable v) (hIv : Integrable v μ)
    (j : Fin q) (hj : MemLp (fun y : HeatCoord q ↦ y j) 2 μ) (a : ℝ) :
    let J := gaussianObsJoint hs μ
    let m := MeasurableSpace.comap (Prod.snd : HeatCoord q × HeatCoord q → HeatCoord q) inferInstance
    J[(fun p : HeatCoord q × HeatCoord q ↦ v p.1-a*gaussianNoiseScore (s:=s) j p)|m]
      =ᵐ[J] fun p ↦
        observationPredictor (gaussianHeatObservation s hs) μ v p.2 -
          a * gaussianObservedScore hs μ j p.2 := by
  intro J m
  have hvi : Integrable (fun p : HeatCoord q × HeatCoord q ↦ v p.1) J := by
    apply (integrable_observationJoint_iff (gaussianHeatObservation s hs) μ _).mpr
    exact observation_density_times_latent_integrable _ μ hv hIv
  have hn := (jointNoiseScore_memLp hs μ j).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hsub := condExp_sub hvi (hn.const_mul a) m
  have hscale := condExp_smul a (gaussianNoiseScore (s:=s) j) m (μ:=J)
  have hvce := gaussian_flux_conditional hs μ hv hIv
  have hnce := gaussianObservedScore_condExp hs μ j hj
  filter_upwards [hsub,hscale,hvce,hnce] with p z₁ z₂ z₃ z₄
  change J[(fun p : HeatCoord q × HeatCoord q ↦ v p.1-a*gaussianNoiseScore (s:=s) j p)|m] p =
    observationPredictor (gaussianHeatObservation s hs) μ v p.2 -
      a*gaussianObservedScore hs μ j p.2
  change J[(fun p : HeatCoord q × HeatCoord q ↦ v p.1-a*gaussianNoiseScore (s:=s) j p)|m] p =
    J[(fun p : HeatCoord q × HeatCoord q ↦ v p.1)|m] p -
      J[(a • gaussianNoiseScore (s:=s) j)|m] p at z₁
  change J[(a • gaussianNoiseScore (s:=s) j)|m] p =
    a * J[gaussianNoiseScore (s:=s) j|m] p at z₂
  rw [z₁,z₂]
  exact congrArg₂ (· - a * ·) z₃.symm z₄

theorem gaussian_affine_flux_rewrite {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]
    (v : HeatCoord q → ℝ) (j : Fin q)
    (hj : Integrable (fun y : HeatCoord q ↦ y j) μ) (a : ℝ) (z : HeatCoord q) :
    let k := gaussianHeatObservation s hs
    let ρ := observationDensity k μ z
    ρ * (observationPredictor k μ v z - a * gaussianObservedScore hs μ j z) =
      observationFlux k μ v z -
        a * deriv (fun t ↦ observationDensity k μ (Function.update z j t)) (z j) := by
  intro k ρ
  have hP := gaussianMass_positive hs μ z
  have he := (gaussian_convolution_hasDerivAt_target hs μ z j).log (by
    rw [Function.update_eq_self]; exact hP.ne')
  rw [Function.update_eq_self] at he
  have HH := he.deriv
  rw [gaussianObservedScore_deriv hs μ j z hj] at HH
  rw [(gaussian_convolution_hasDerivAt_target hs μ z j).deriv]
  change gaussianObservedScore hs μ j z = (∫ y,
    -(z j-y j)/(2*(s:ℝ)) * gaussianHeatDensity s (y,z) ∂μ)/ρ at HH
  rw [mul_sub, density_mul_predictor _ μ (gaussianMass_positive hs μ),
    mul_left_comm ρ a,HH,mul_div_cancel₀ _ hP.ne']

#print axioms observed_affine_heat_flux_condExp
#print axioms gaussian_affine_flux_rewrite
end
end WassersteinHarmonicMapUniqueness
