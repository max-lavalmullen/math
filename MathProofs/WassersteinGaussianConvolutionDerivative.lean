import MathProofs.WassersteinGaussianScore
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiate the actual convolution in a target coordinate even
when the starting law is entirely singular. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianHeatDensity_exp_sum (s : ℝ≥0) {q : ℕ} (y z : Fin q → ℝ) :
    gaussianHeatDensity s (y,z) = (Real.sqrt (2 * Real.pi * (2 * (s : ℝ))))⁻¹ ^ q *
      Real.exp (∑ j : Fin q, -((z j-y j)^2 / (2 * (2 * (s : ℝ))))) := by
  simp only [gaussianHeatDensity, gaussianPDFReal_def, NNReal.coe_mul,
    NNReal.coe_ofNat, neg_div, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Real.exp_sum]

theorem gaussianHeatDensity_derivative_uniform {s : ℝ≥0} (hs : s ≠ 0) {q : ℕ}
    (y z : Fin q → ℝ) (j : Fin q) :
    ‖-(z j-y j) / (2 * (s : ℝ)) * gaussianHeatDensity s (y,z)‖ ≤
      ((Real.sqrt (2 * Real.pi * (2 * (s : ℝ))))⁻¹ ^ q / (2 * (s : ℝ))) *
        (1 + 2 * (2 * (s : ℝ))) := by
  have hsR : 0 < (s : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hs)
  let c : ℝ := 2 * (2 * (s : ℝ))
  let K : ℝ := (Real.sqrt (2 * Real.pi * (2 * (s : ℝ))))⁻¹ ^ q
  have hc : 0 < c := by dsimp [c]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hsum : (∑ i : Fin q, -((z i-y i)^2 / c)) ≤ -((z j-y j)^2 / c) := by
    have h := Finset.single_le_sum
      (f := fun i : Fin q ↦ (z i-y i)^2 / c)
      (fun i _ ↦ div_nonneg (sq_nonneg _) hc.le) (Finset.mem_univ j)
    simpa only [Finset.sum_neg_distrib,neg_le_neg_iff] using (neg_le_neg h)
  have hb : gaussianHeatDensity s (y,z) ≤ K * Real.exp (-((z j-y j)^2 / c)) := by
    rw [gaussianHeatDensity_exp_sum]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hK
  have hpos : 0 ≤ 2 * (s : ℝ) := by positivity
  rw [Real.norm_eq_abs,abs_mul,abs_div,abs_neg,abs_of_nonneg hpos,
    abs_of_nonneg (gaussianHeatDensity_nonneg s (y,z))]
  change |z j-y j| / (2 * (s : ℝ)) * gaussianHeatDensity s (y,z) ≤
      K / (2 * (s : ℝ)) * (1+c)
  calc
    _ ≤ |z j-y j| / (2 * (s : ℝ)) * (K * Real.exp (-((z j-y j)^2 / c))) :=
      mul_le_mul_of_nonneg_left hb (div_nonneg (abs_nonneg _) hpos)
    _ = (K / (2 * (s : ℝ))) * (|z j-y j| * Real.exp (-((z j-y j)^2 / c))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (gaussian_scaled_displacement_bound _ hc)
      (div_nonneg hK hpos)

theorem gaussian_convolution_hasDerivAt_target {s : ℝ≥0} (hs : s ≠ 0) {q : ℕ}
    (μ : Measure (Fin q → ℝ)) [IsFiniteMeasure μ] (z : Fin q → ℝ) (j : Fin q) :
    HasDerivAt (fun t ↦ observationDensity (gaussianHeatObservation s hs) μ (Function.update z j t))
      (∫ y, -(z j-y j) / (2 * (s : ℝ)) * gaussianHeatDensity s (y,z) ∂μ) (z j) := by
  classical
  let F (t : ℝ) (y : Fin q → ℝ) := gaussianHeatDensity s (y,Function.update z j t)
  let D (t : ℝ) (y : Fin q → ℝ) :=
    -(t-y j) / (2 * (s : ℝ)) * gaussianHeatDensity s (y,Function.update z j t)
  let K : ℝ := ((Real.sqrt (2 * Real.pi * (2 * (s : ℝ))))⁻¹ ^ q / (2 * (s : ℝ))) *
    (1 + 2 * (2 * (s : ℝ)))
  have hF (t : ℝ) : Measurable (F t) :=
    (gaussianHeatDensity_measurable s q).comp (measurable_id.prodMk measurable_const)
  have hD (t : ℝ) : Measurable (D t) :=
    (((measurable_const.sub (measurable_pi_apply j)).neg.div_const _).mul (hF t))
  have hFi : Integrable (F (z j)) μ := by
    apply (integrable_const ((Real.sqrt (2 * Real.pi * (2 * (s : ℝ))))⁻¹ ^ q)).mono'
      (hF (z j)).aestronglyMeasurable
    refine Eventually.of_forall (fun y ↦ ?_)
    dsimp [F]
    rw [abs_of_nonneg (gaussianHeatDensity_nonneg _ _)]
    exact gaussianHeatDensity_uniform _ _ _
  have hb (y : Fin q → ℝ) (t : ℝ) : ‖D t y‖ ≤ K := by
    simpa only [D, Function.update_self] using
      gaussianHeatDensity_derivative_uniform hs y (Function.update z j t) j
  have hd (y : Fin q → ℝ) (t : ℝ) : HasDerivAt (F · y) (D t y) t := by
    simpa only [F, D, Function.update_self, Function.update_idem] using
      gaussianHeatDensity_hasDerivAt_target hs y (Function.update z j t) j
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F)
    (F' := D) (x₀ := z j) (ε := 1) (bound := fun _ ↦ K) one_pos
    (Eventually.of_forall (fun t ↦ (hF t).aestronglyMeasurable)) hFi
    (hD (z j)).aestronglyMeasurable (Eventually.of_forall (fun y t _ ↦ hb y t))
    (integrable_const K) (Eventually.of_forall (fun y t _ ↦ hd y t))
  simpa only [F,D,Function.update_eq_self,observationDensity,gaussianHeatObservation] using H.2

#print axioms gaussianHeatDensity_derivative_uniform
#print axioms gaussian_convolution_hasDerivAt_target
end
end WassersteinHarmonicMapUniqueness
