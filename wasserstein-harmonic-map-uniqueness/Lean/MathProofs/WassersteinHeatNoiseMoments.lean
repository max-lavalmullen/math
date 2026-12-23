import MathProofs.WassersteinGaussianJoint

/-! Identify the noise law as the actual product of independent real heat
Gaussians, then record its coordinate second moments. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators MeasureTheory
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem heatNoise_eq_pi {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0) :
    heatNoise q s = Measure.pi (fun _ : Fin q ↦ gaussianReal 0 (2*s)) := by
  symm
  apply Measure.pi_eq
  intro A hA
  let R := Set.pi univ A
  let g : Fin q → ℝ → ℝ := fun _ ↦ gaussianPDFReal 0 (2*s)
  let f (i : Fin q) := (A i).indicator (g i)
  have hR : MeasurableSet R := MeasurableSet.pi countable_univ (fun i _ ↦ hA i)
  have hf (i : Fin q) : Integrable (f i) volume :=
    (integrable_gaussianPDFReal _ _).indicator (hA i)
  have hfactor (z : HeatCoord q) : R.indicator (fun n ↦ gaussianHeatDensity s (0,n)) z =
      ∏ i, f i (z i) := by
    by_cases hz : z ∈ R
    · have hzx := mem_univ_pi.mp hz
      simp only [indicator_of_mem hz, gaussianHeatDensity]
      exact Finset.prod_congr rfl (fun i _ ↦ by simp [f,g,hzx i])
    · rw [indicator_of_notMem hz]
      have hn : ∃ i, z i ∉ A i := by
        by_contra! h; exact hz (mem_univ_pi.mpr h)
      obtain ⟨i,hi⟩ := hn
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  have hD : Integrable (R.indicator (fun n ↦ gaussianHeatDensity s (0,n))) volume := by
    rw [show R.indicator (fun n ↦ gaussianHeatDensity s (0,n)) =
      (fun z ↦ ∏ i, f i (z i)) from funext hfactor, volume_pi]
    exact Integrable.fintype_prod hf
  have hf₀ : 0 ≤ᵐ[volume] (R.indicator (fun n ↦ gaussianHeatDensity s (0,n))) :=
    Eventually.of_forall (fun z ↦ indicator_nonneg (fun n _ ↦ gaussianHeatDensity_nonneg s (0,n)) z)
  have hh : R.indicator (fun n ↦ ENNReal.ofReal (gaussianHeatDensity s (0,n))) =
      (fun n ↦ ENNReal.ofReal (R.indicator (fun n ↦ gaussianHeatDensity s (0,n)) n)) := by
    funext n; by_cases h : n ∈ R <;> simp [h]
  change heatNoise q s R = _
  rw [heatNoise,withDensity_apply _ hR,← lintegral_indicator hR,hh,
    ← ofReal_integral_eq_lintegral_ofReal hD hf₀]
  simp_rw [hfactor]
  rw [integral_fintype_prod_volume_eq_prod f, ENNReal.ofReal_prod_of_nonneg
    (fun i _ ↦ integral_nonneg (fun z ↦ indicator_nonneg (fun x _ ↦ gaussianPDFReal_nonneg _ _ x) z))]
  exact Finset.prod_congr rfl (fun i _ ↦ by
    rw [gaussianReal_apply_eq_integral _ (mul_ne_zero (by norm_num) hs),
      ← integral_indicator (hA i)])

theorem heatNoise_eval_preserving {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0) (j : Fin q) :
    MeasurePreserving (Function.eval j) (heatNoise q s) (gaussianReal 0 (2*s)) := by
  rw [heatNoise_eq_pi hs]
  exact measurePreserving_eval (μ := fun _ : Fin q ↦ gaussianReal 0 (2*s)) j

theorem heatNoise_eval_memLp {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0) (j : Fin q) :
    MemLp (fun z : HeatCoord q ↦ z j) 2 (heatNoise q s) :=
  (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving (heatNoise_eval_preserving hs j)

theorem heatNoise_eval_sq {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0) (j : Fin q) :
    (∫ n : HeatCoord q, (n j)^2 ∂heatNoise q s) = 2 * (s : ℝ) := by
  let P := heatNoise_eval_preserving hs j
  rw [← integral_map P.measurable.aemeasurable (f := fun x : ℝ ↦ x^2)
    (measurable_id.pow_const 2).aestronglyMeasurable, P.map_eq]
  have H := variance_fun_id_gaussianReal (μ := 0) (v := 2*s)
  rw [variance_eq_integral (show AEMeasurable (fun x : ℝ ↦ x) (gaussianReal 0 (2*s)) from measurable_id.aemeasurable)] at H
  simpa only [integral_id_gaussianReal,sub_zero,NNReal.coe_mul,NNReal.coe_ofNat] using H

#print axioms heatNoise_eq_pi
#print axioms heatNoise_eval_sq
end
end WassersteinHarmonicMapUniqueness
