import MathProofs.WassersteinHeatKernelScale
import MathProofs.WassersteinTiltedEnergyDefect
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! At positive amplitude, the retained latent observation law is the
actual Gaussian joint law, and the tilted score predictor has its exact
conditional pairing against every L² observation test. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussian_joint_amplitude {q : ℕ} (μ : Measure (HeatCoord q))
    [IsProbabilityMeasure μ] {b : ℝ} (hb : 0 < b) :
    let s := amplitudeHeatTime b
    let hs : s ≠ 0 := by
      intro e
      exact (sq_pos_of_ne_zero hb.ne').ne' (congrArg (fun t : ℝ≥0 ↦ (t:ℝ)) e)
    gaussianObsJoint hs μ =
      (μ.prod (heatNoise q 1)).map (fun p ↦ (p.1,p.1+b • p.2)) := by
  intro s hs
  have hScale : (heatNoise q 1).map (fun n : HeatCoord q ↦ b • n) = heatNoise q s := by
    have H := heatNoise_scale (q:=q) hs
    change (heatNoise q 1).map (fun n : HeatCoord q ↦ Real.sqrt (b^2) • n) = heatNoise q s at H
    rwa [Real.sqrt_sq hb.le] at H
  letI := heatNoise_probability q (show (1:ℝ≥0) ≠ 0 by norm_num)
  have sc : Measurable (fun n : HeatCoord q ↦ b • n) := measurable_const.smul measurable_id
  have M := Measure.map_prod_map μ (heatNoise q 1) (f:=id) measurable_id sc
  rw [Measure.map_id] at M
  change observationJoint (gaussianHeatObservation s hs) μ = _
  rw [gaussian_joint_independent hs μ,← hScale,M,
    Measure.map_map (measurable_fst.prodMk (measurable_snd.add measurable_fst))
      (measurable_id.prodMap sc)]
  apply congrArg (fun f ↦ (μ.prod (heatNoise q 1)).map f)
  funext p
  simp [Function.comp_def, add_comm]

theorem gaussian_affine_conditional_pairing {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]
    {v g : HeatCoord q → ℝ} (mv : Measurable v) (iv : MemLp v 2 μ)
    (mg : Measurable g) (ig : MemLp g 2 (actualHeatLaw hs μ))
    (j : Fin q) (ij : MemLp (fun y : HeatCoord q ↦ y j) 2 μ) (a : ℝ) :
    let W (z : HeatCoord q) :=
      observationPredictor (gaussianHeatObservation s hs) μ v z-a*gaussianObservedScore hs μ j z
    (∫ z, W z*g z ∂actualHeatLaw hs μ) =
      ∫ p, (v p.1-a*gaussianNoiseScore (s:=s) j p)*g p.2 ∂gaussianObsJoint hs μ := by
  intro W
  let J := gaussianObsJoint hs μ
  have hm := (measurable_snd : Measurable (Prod.snd : HeatCoord q × HeatCoord q → HeatCoord q)).comap_le
  let F (p : HeatCoord q × HeatCoord q) := v p.1-a*gaussianNoiseScore (s:=s) j p
  let U (p : HeatCoord q × HeatCoord q) := g p.2
  have ip : MemLp (fun p : HeatCoord q × HeatCoord q ↦ v p.1) 2 J :=
    iv.comp_measurePreserving ⟨measurable_fst,observationJoint_fst _ μ⟩
  have iF : MemLp F 2 J := ip.sub ((jointNoiseScore_memLp hs μ j).const_mul a)
  have iU : MemLp U 2 J := ig.comp_measurePreserving ⟨measurable_snd,rfl⟩
  have uM : @Measurable _ ℝ (MeasurableSpace.comap (Prod.snd : HeatCoord q × HeatCoord q → HeatCoord q) inferInstance) _ U :=
    mg.comp (Measurable.of_comap_le le_rfl)
  have c := condExp_mul_of_stronglyMeasurable_right (μ:=J) uM.stronglyMeasurable
    (iF.integrable_mul iU) (iF.integrable (by norm_num))
  have fW := observed_affine_heat_flux_condExp hs μ mv (iv.integrable (by norm_num)) j ij a
  have cW : J[F*U|MeasurableSpace.comap (Prod.snd : HeatCoord q × HeatCoord q → HeatCoord q) inferInstance] =ᵐ[J] fun p ↦ W p.2*g p.2 := by
    refine c.trans ?_
    filter_upwards [fW] with p hp
    change J[F|MeasurableSpace.comap (Prod.snd : HeatCoord q × HeatCoord q → HeatCoord q) inferInstance] p = W p.2 at hp
    change J[F|MeasurableSpace.comap (Prod.snd : HeatCoord q × HeatCoord q → HeatCoord q) inferInstance] p * g p.2 = _
    rw [hp]
  have mW : Measurable W := (observation_predictor_measurable _ μ mv).sub
    ((gaussianObservedScore_measurable hs μ j).const_mul a)
  rw [actualHeatLaw,integral_map (μ:=J) measurable_snd.aemeasurable (mW.mul mg).aestronglyMeasurable,
    ← integral_congr_ae cW,integral_condExp hm]
  rfl

#print axioms gaussian_joint_amplitude
#print axioms gaussian_affine_conditional_pairing
end
end WassersteinHarmonicMapUniqueness
