import MathProofs.WassersteinHeatNoiseMoments
import Mathlib.Probability.Independence.Integration

/-! Moment identities for the actual Gaussian heat transition. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators MeasureTheory
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem heatNoise_eval_integrable {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0) (i : Fin q) :
    Integrable (fun z : HeatCoord q ↦ z i) (heatNoise q s) := by
  haveI := heatNoise_probability q hs
  exact (heatNoise_eval_memLp hs i).integrable (by norm_num)

theorem heatNoise_eval_mean {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0) (i : Fin q) :
    (∫ z : HeatCoord q, z i ∂heatNoise q s) = 0 := by
  let P := heatNoise_eval_preserving hs i
  have I := integral_map (μ := heatNoise q s) P.measurable.aemeasurable
    (f := fun u : ℝ ↦ u) continuous_id.aestronglyMeasurable
  rw [P.map_eq, integral_id_gaussianReal] at I
  exact I.symm

theorem heatNoise_eval_cross_integrable {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0) (i j : Fin q) :
    Integrable (fun z : HeatCoord q ↦ z i * z j) (heatNoise q s) := by
  exact (heatNoise_eval_memLp hs i).integrable_mul (heatNoise_eval_memLp hs j)

theorem heatNoise_eval_cross {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0) (i j : Fin q) :
    (∫ z : HeatCoord q, z i * z j ∂heatNoise q s) = if i = j then 2 * (s : ℝ) else 0 := by
  split_ifs with hij
  · subst j
    simpa only [pow_two] using heatNoise_eval_sq hs i
  · have H : iIndepFun (fun i (z : HeatCoord q) ↦ z i) (heatNoise q s) := by
      rw [heatNoise_eq_pi hs]
      exact iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ measurable_id.aemeasurable)
    have J := (H.indepFun hij).integral_mul_eq_mul_integral
      (heatNoise_eval_integrable hs i).aestronglyMeasurable
      (heatNoise_eval_integrable hs j).aestronglyMeasurable
    simpa only [Pi.mul_apply, heatNoise_eval_mean hs i, zero_mul] using J

theorem heatNoise_eval_abs_cube_integrable {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0) (i : Fin q) :
    Integrable (fun z : HeatCoord q ↦ |z i| ^ 3) (heatNoise q s) := by
  let P := heatNoise_eval_preserving hs i
  have H : MemLp (fun x : ℝ ↦ x) 3 (gaussianReal 0 (2*s)) :=
    memLp_id_gaussianReal' 3 (by norm_num)
  have L := H.integrable_norm_pow (by norm_num : (3 : ℕ) ≠ 0)
  simpa only [Real.norm_eq_abs, Function.comp_def] using (P.integrable_comp L.aestronglyMeasurable).2 L

theorem heatNoise_scale {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0) :
    (heatNoise q 1).map (fun z (i : Fin q) ↦ Real.sqrt (s : ℝ) * z i) =
      heatNoise q s := by
  let f : Fin q → ℝ → ℝ := fun _ x ↦ Real.sqrt (s : ℝ) * x
  change (heatNoise q 1).map (fun z i ↦ f i (z i)) = heatNoise q s
  rw [heatNoise_eq_pi (by norm_num : (1 : ℝ≥0) ≠ 0), heatNoise_eq_pi hs,
    Measure.pi_map_pi (f := f) (fun _ ↦ (measurable_const.mul measurable_id).aemeasurable)]
  congr 1
  funext i
  dsimp [f]
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  simp [Real.sq_sqrt s.coe_nonneg, mul_comm]

#print axioms heatNoise_eval_cross
#print axioms heatNoise_eval_abs_cube_integrable
#print axioms heatNoise_scale
end
end WassersteinHarmonicMapUniqueness
