import MathProofs.WassersteinEntropyHeatMoment
import MathProofs.WassersteinHeatFluxConditional

/-! The kinetic defect retains the negative Fisher term after writing the
mixed term using the tilted flux. It is an exact L² identity. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem tilted_energy_defect_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p s : X → ℝ} (hp : MemLp p 2 μ) (hs : MemLp s 2 μ) (a old : ℝ) :
    let w (x : X) := p x-a*s x
    (1/2:ℝ)*((∫ x,w x^2 ∂μ)-old) =
      -(1/2:ℝ)*(old-(∫ x,p x^2 ∂μ)) - a*(∫ x,w x*s x ∂μ) -
        (1/2:ℝ)*a^2*(∫ x,s x^2 ∂μ) := by
  intro w
  have hw : MemLp w 2 μ := hp.sub (hs.const_mul a)
  have Ip := (memLp_two_iff_integrable_sq hp.aestronglyMeasurable).mp hp
  have Is := (memLp_two_iff_integrable_sq hs.aestronglyMeasurable).mp hs
  have Iws := hw.integrable_mul hs
  have L : (∫ x, w x^2 ∂μ) =
      (∫ x,p x^2 ∂μ)-(2*a)*(∫ x,w x*s x ∂μ)-a^2*(∫ x,s x^2 ∂μ) := by
    calc
      _ = ∫ x,p x^2-(2*a)*(w x*s x)-a^2*s x^2 ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ by dsimp [w]; ring
      _ = (∫ x,p x^2-(2*a)*(w x*s x) ∂μ) - (∫ x,a^2*s x^2 ∂μ) :=
        integral_sub (Ip.sub (Iws.const_mul (2*a))) (Is.const_mul (a^2))
      _ = _ := by
        have H : (∫ x,p x^2-(2*a)*(w x*s x) ∂μ) =
            (∫ x,p x^2 ∂μ)-(∫ x,(2*a)*(w x*s x) ∂μ) :=
          integral_sub Ip (Iws.const_mul (2*a))
        rw [H,integral_const_mul,integral_const_mul]
  rw [L]
  ring

theorem observation_predictor_memLp_prob {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ] {v : HeatCoord q → ℝ}
    (mv : Measurable v) (iv : MemLp v 2 μ) :
    MemLp (observationPredictor (gaussianHeatObservation s hs) μ v) 2 (actualHeatLaw hs μ) := by
  let δ := gaussianObsJoint hs μ
  have hm := (measurable_snd : Measurable (Prod.snd : HeatCoord q × HeatCoord q → HeatCoord q)).comap_le
  have hh : MemLp (fun p : HeatCoord q × HeatCoord q ↦ v p.1) 2 δ :=
    iv.comp_measurePreserving ⟨measurable_fst, observationJoint_fst _ μ⟩
  let W : Lp ℝ 2 δ := condExpL2 ℝ ℝ hm (hh.toLp _)
  have hC := hh.condExpL2_ae_eq_condExp' (𝕜:=ℝ) hm (hh.integrable (by norm_num))
  have hc := gaussian_flux_conditional hs μ mv (iv.integrable (by norm_num))
  have e : (fun p : HeatCoord q × HeatCoord q ↦ observationPredictor (gaussianHeatObservation s hs) μ v p.2)
      =ᵐ[δ] W := hc.trans hC.symm
  apply (memLp_map_measure_iff (observation_predictor_measurable _ μ mv).aestronglyMeasurable
    measurable_snd.aemeasurable).mpr
  exact (Lp.memLp W).ae_eq e.symm

theorem gaussian_observed_score_memLp_prob {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ] (j : Fin q)
    (ij : MemLp (fun y : HeatCoord q ↦ y j) 2 μ) :
    MemLp (gaussianObservedScore hs μ j) 2 (actualHeatLaw hs μ) := by
  let δ := gaussianObsJoint hs μ
  have hm := (measurable_snd : Measurable (Prod.snd : HeatCoord q × HeatCoord q → HeatCoord q)).comap_le
  have hh := jointNoiseScore_memLp hs μ j
  let W : Lp ℝ 2 δ := condExpL2 ℝ ℝ hm (hh.toLp _)
  have hC := hh.condExpL2_ae_eq_condExp' (𝕜:=ℝ) hm (hh.integrable (by norm_num))
  have hc := gaussianObservedScore_condExp hs μ j ij
  have e : (fun p : HeatCoord q × HeatCoord q ↦ gaussianObservedScore hs μ j p.2) =ᵐ[δ] W :=
    hc.symm.trans hC.symm
  apply (memLp_map_measure_iff (gaussianObservedScore_measurable hs μ j).aestronglyMeasurable
    measurable_snd.aemeasurable).mpr
  exact (Lp.memLp W).ae_eq e.symm

#print axioms tilted_energy_defect_integral
#print axioms observation_predictor_memLp_prob
#print axioms gaussian_observed_score_memLp_prob
end
end WassersteinHarmonicMapUniqueness
