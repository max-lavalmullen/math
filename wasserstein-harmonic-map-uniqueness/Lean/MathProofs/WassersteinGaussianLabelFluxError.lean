import MathProofs.WassersteinGaussianLabelDefect

/-! The bounded-label commutator in the transport equation is exactly
the heat mass times the checked posterior covariance. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianLabelFlux_error_eq_density_mul_covariance {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ] (z : HeatCoord q)
    {h v : HeatCoord q → ℝ} (mh : Measurable h) (hb : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (mv : Measurable v) (hv : MemLp v 2 μ) :
    observationFlux (gaussianHeatObservation s hs) μ (fun y ↦ h y*v y) z -
      observationPredictor (gaussianHeatObservation s hs) μ h z *
        observationFlux (gaussianHeatObservation s hs) μ v z =
      observationDensity (gaussianHeatObservation s hs) μ z * gaussianLabelCovariance hs μ h v z := by
  let k := gaussianHeatObservation (q:=q) s hs
  let π := gaussianPosteriorLaw hs μ z
  letI : IsProbabilityMeasure π := gaussianPosteriorLaw_probability hs μ z
  let a := observationPredictor k μ h z
  let c := observationPredictor k μ v z
  let ρ := observationDensity k μ z
  have H : MemLp h 2 π := MemLp.of_bound mh.aestronglyMeasurable 1 (Eventually.of_forall fun y ↦ by
    rw [Real.norm_eq_abs,abs_of_nonneg (hb y).1]
    exact (hb y).2)
  have V : MemLp v 2 π := (memLp_two_iff_integrable_sq mv.aestronglyMeasurable).mpr
    (gaussianPosteriorLaw_integrable hs μ z (mv.pow_const 2)
      ((memLp_two_iff_integrable_sq mv.aestronglyMeasurable).mp hv))
  have IH := H.integrable (by norm_num)
  have IV := V.integrable (by norm_num)
  have IM : Integrable (fun y ↦ h y*v y) π := H.integrable_mul V
  have ea : (∫ y,h y ∂π) = a := gaussianPosteriorLaw_integral hs μ z h
  have ec : (∫ y,v y ∂π) = c := gaussianPosteriorLaw_integral hs μ z v
  have E : gaussianLabelCovariance hs μ h v z = (∫ y,h y*v y ∂π)-a*c := by
    calc
      _ = ∫ y, ((h y*v y-a*v y)-c*h y)+a*c ∂π := by
        apply integral_congr_ae
        exact Eventually.of_forall fun _ ↦ by ring
      _ = _ := by
        have U : (∫ y, ((h y*v y-a*v y)-c*h y)+a*c ∂π) =
            (∫ y,(h y*v y-a*v y)-c*h y ∂π)+(∫ _ : HeatCoord q,a*c ∂π) :=
          integral_add ((IM.sub (IV.const_mul a)).sub (IH.const_mul c)) (integrable_const _)
        rw [U]
        have T : (∫ y,(h y*v y-a*v y)-c*h y ∂π) =
            (∫ y,h y*v y-a*v y ∂π) - (∫ y,c*h y ∂π) :=
          integral_sub (IM.sub (IV.const_mul a)) (IH.const_mul c)
        have S : (∫ y,h y*v y-a*v y ∂π) =
            (∫ y,h y*v y ∂π) - (∫ y,a*v y ∂π) := integral_sub IM (IV.const_mul a)
        rw [T,S,integral_const_mul,integral_const_mul,ea,ec,integral_const,
          Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
        ring
  have M : ρ*(∫ y,h y*v y ∂π) = observationFlux k μ (fun y ↦ h y*v y) z :=
    gaussianPosterior_density_mul_integral hs μ z (fun y ↦ h y*v y)
  have F : ρ*c = observationFlux k μ v z := density_mul_predictor k μ (gaussianMass_positive hs μ) z
  change observationFlux k μ (fun y ↦ h y*v y) z-a*observationFlux k μ v z =
    ρ*gaussianLabelCovariance hs μ h v z
  rw [E,← M,← F]
  ring

#print axioms gaussianLabelFlux_error_eq_density_mul_covariance
end
end WassersteinHarmonicMapUniqueness
