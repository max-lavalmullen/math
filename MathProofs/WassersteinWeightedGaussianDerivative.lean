import MathProofs.WassersteinGaussianConvolutionDerivative
import MathProofs.WassersteinGaussianUniformTails

/-! Differentiate the actual weighted heat flux against signed integrable
latent velocities, and bound its derivative uniformly on positive slices. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussian_weighted_flux_hasDerivAt {s : ℝ≥0} (hs : s ≠ 0) {q : ℕ}
    (μ : Measure (Fin q → ℝ)) [IsFiniteMeasure μ]
    {v : (Fin q → ℝ) → ℝ} (hv : Measurable v) (hIv : Integrable v μ)
    (z : Fin q → ℝ) (j : Fin q) :
    HasDerivAt (fun t ↦ observationFlux (gaussianHeatObservation s hs) μ v (Function.update z j t))
      (∫ y, (-(z j-y j) / (2 * (s : ℝ)) * gaussianHeatDensity s (y,z)) * v y ∂μ) (z j) := by
  classical
  let F (t : ℝ) (y : Fin q → ℝ) := gaussianHeatDensity s (y,Function.update z j t) * v y
  let D (t : ℝ) (y : Fin q → ℝ) :=
    (-(t-y j) / (2 * (s : ℝ)) * gaussianHeatDensity s (y,Function.update z j t)) * v y
  let N : ℝ := (Real.sqrt (2 * Real.pi * (2 * (s : ℝ))))⁻¹ ^ q
  let K : ℝ := (N / (2 * (s : ℝ))) * (1 + 2 * (2 * (s : ℝ)))
  have hG (t : ℝ) : Measurable (fun y ↦ gaussianHeatDensity s (y,Function.update z j t)) :=
    (gaussianHeatDensity_measurable s q).comp (measurable_id.prodMk measurable_const)
  have hF (t : ℝ) : Measurable (F t) := (hG t).mul hv
  have hD (t : ℝ) : Measurable (D t) :=
    ((((measurable_const.sub (measurable_pi_apply j)).neg.div_const _).mul (hG t)).mul hv)
  have hFi : Integrable (F (z j)) μ := by
    apply (hIv.norm.const_mul N).mono' (hF (z j)).aestronglyMeasurable
    refine Eventually.of_forall (fun y ↦ ?_)
    dsimp [F]
    rw [abs_mul,abs_of_nonneg (gaussianHeatDensity_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (gaussianHeatDensity_uniform _ _ _) (abs_nonneg _)
  have hb (y : Fin q → ℝ) (t : ℝ) : ‖D t y‖ ≤ K * ‖v y‖ := by
    dsimp only [D]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (by
      simpa only [K,N,Function.update_self] using
        gaussianHeatDensity_derivative_uniform hs y (Function.update z j t) j) (norm_nonneg _)
  have hd (y : Fin q → ℝ) (t : ℝ) : HasDerivAt (F · y) (D t y) t := by
    simpa only [F, D, Function.update_self, Function.update_idem] using
      (gaussianHeatDensity_hasDerivAt_target hs y (Function.update z j t) j).mul_const (v y)
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F)
    (F' := D) (x₀ := z j) (ε := 1) (bound := fun y ↦ K * ‖v y‖) one_pos
    (Eventually.of_forall (fun t ↦ (hF t).aestronglyMeasurable)) hFi
    (hD (z j)).aestronglyMeasurable (Eventually.of_forall (fun y t _ ↦ hb y t))
    (hIv.norm.const_mul K) (Eventually.of_forall (fun y t _ ↦ hd y t))
  simpa only [F,D,Function.update_eq_self,observationFlux,gaussianHeatObservation] using H.2

theorem gaussian_derivative_uniform_on_slice {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    {a b : ℝ} (ha : 0 < a) (hs₁ : a ≤ (s:ℝ)) (hs₂ : (s:ℝ) ≤ b)
    (y z : Fin q → ℝ) (j : Fin q) :
    ‖-(z j-y j) / (2*(s:ℝ)) * gaussianHeatDensity s (y,z)‖ ≤
      (heatNormalizingConstant q a/(2*a)) * (1+4*b) := by
  have e : (Real.sqrt (2 * Real.pi * (2 * (s : ℝ))))⁻¹ ^ q =
      heatNormalizingConstant q s := by unfold heatNormalizingConstant; congr 3 <;> ring
  have H := gaussianHeatDensity_derivative_uniform hs y z j
  rw [e] at H
  have h0 : 0 ≤ heatNormalizingConstant q (s:ℝ) := by unfold heatNormalizingConstant; positivity
  have h1 : 0 ≤ heatNormalizingConstant q a := by unfold heatNormalizingConstant; positivity
  have hS : 0 < (s:ℝ) := ha.trans_le hs₁
  have hD : heatNormalizingConstant q s/(2*(s:ℝ)) ≤ heatNormalizingConstant q a/(2*a) := by
    exact (div_le_div_of_nonneg_left h0 (by positivity) (by linarith : 2*a ≤ 2*(s:ℝ))).trans
      (div_le_div_of_nonneg_right (heatNormalizingConstant_antitone ha hs₁) (by positivity))
  exact H.trans (mul_le_mul hD (by linarith) (by positivity) (by positivity))

theorem gaussian_weighted_flux_derivative_on_slice {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    {a b : ℝ} (ha : 0 < a) (hs₁ : a ≤ (s:ℝ)) (hs₂ : (s:ℝ) ≤ b)
    (μ : Measure (Fin q → ℝ)) [IsFiniteMeasure μ]
    {v : (Fin q → ℝ) → ℝ} (hv : Measurable v) (hIv : Integrable v μ)
    (z : Fin q → ℝ) (j : Fin q) :
    |deriv (fun t ↦ observationFlux (gaussianHeatObservation s hs) μ v (Function.update z j t)) (z j)| ≤
      ((heatNormalizingConstant q a/(2*a)) * (1+4*b)) * ∫ y, |v y| ∂μ := by
  let C := (heatNormalizingConstant q a/(2*a)) * (1+4*b)
  rw [(gaussian_weighted_flux_hasDerivAt hs μ hv hIv z j).deriv, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hIv.abs.const_mul C) (Eventually.of_forall fun y ↦ by
    change ‖(-(z j-y j) / (2 * (s:ℝ)) * gaussianHeatDensity s (y,z)) * v y‖ ≤ C * |v y|
    rw [norm_mul,Real.norm_eq_abs (v y)]
    exact mul_le_mul_of_nonneg_right (gaussian_derivative_uniform_on_slice hs ha hs₁ hs₂ y z j) (abs_nonneg _))

#print axioms gaussian_weighted_flux_hasDerivAt
#print axioms gaussian_weighted_flux_derivative_on_slice
end
end WassersteinHarmonicMapUniqueness
