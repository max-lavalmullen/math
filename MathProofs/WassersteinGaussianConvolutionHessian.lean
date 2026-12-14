import MathProofs.WassersteinGaussianPolynomialTail
import MathProofs.WassersteinWeightedGaussianDerivative

/-! The real heat mixture's second coordinate derivatives are obtained
by differentiation of the actual Gaussian convolution. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussian_real_density_second_uniform {q : ℕ} {t : ℝ} (ht : 0 < t)
    (y z : HeatCoord q) (j : Fin q) :
    |gaussianRealHeatKernel t y z * ((z j-y j)^2/(4*t^2)-1/(2*t))| ≤
      heatNormalizingConstant q t * (1/t+1/(2*t)) := by
  let G := gaussianRealHeatKernel t y z
  let P := ∑ k,(z k-y k)^2
  let N := heatNormalizingConstant q t
  have hN : 0 ≤ N := by unfold N heatNormalizingConstant; positivity
  have hG : 0 ≤ G := by unfold G gaussianRealHeatKernel; positivity
  have Gbound : G ≤ N := by
    unfold G gaussianRealHeatKernel N
    apply mul_le_of_le_one_right hN
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (by positivity)
  have H := weighted_squared_displacement_bound ht y z
  change P/(4*t)*G ≤ N at H
  have H1 : G*((z j-y j)^2/(4*t^2)) ≤ N/t := by
    calc
      _ ≤ G*(P/(4*t^2)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Finset.single_le_sum (fun k _ ↦ sq_nonneg (z k-y k))
          (Finset.mem_univ j)) (by positivity)) hG
      _ = (P/(4*t)*G)/t := by field_simp [ht.ne']; ring
      _ ≤ _ := div_le_div_of_nonneg_right H ht.le
  have H2 : G*(1/(2*t)) ≤ N*(1/(2*t)) :=
    mul_le_mul_of_nonneg_right Gbound (by positivity)
  change |G*((z j-y j)^2/(4*t^2)-1/(2*t))| ≤ N*(1/t+1/(2*t))
  rw [abs_mul,abs_of_nonneg hG]
  have b : |(z j-y j)^2/(4*t^2)-1/(2*t)| ≤ (z j-y j)^2/(4*t^2)+1/(2*t) := by
    have h := abs_sub_le ((z j-y j)^2/(4*t^2)) 0 (1/(2*t))
    simpa only [sub_zero,zero_sub,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (z j-y j)^2/(4*t^2)),
      abs_of_nonneg (by positivity : 0 ≤ 1/(2*t))] using h
  refine (mul_le_mul_of_nonneg_left b hG).trans ?_
  rw [mul_add,mul_add]
  exact add_le_add (by simpa only [mul_one_div] using H1) H2

theorem gaussianRealHeatKernel_measurable_left {q : ℕ} (t : ℝ) (z : HeatCoord q) :
    Measurable (fun y : HeatCoord q ↦ gaussianRealHeatKernel t y z) := by
  unfold gaussianRealHeatKernel
  exact measurable_const.mul ((Finset.measurable_sum _ fun j _ ↦
    (measurable_const.sub (measurable_pi_apply j)).pow_const 2).neg.div_const _).exp

theorem gaussian_convolution_second_derivative {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsFiniteMeasure μ] (z : HeatCoord q) (j : Fin q) :
    HasDerivAt (fun u ↦ deriv
      (fun v ↦ observationDensity (gaussianHeatObservation s hs) μ (Function.update z j v)) u)
      (∫ y, gaussianHeatDensity s (y,z) * ((z j-y j)^2/(4*(s:ℝ)^2)-1/(2*(s:ℝ))) ∂μ) (z j) := by
  classical
  have hS : 0 < (s:ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hs
  let D (u : ℝ) (y : HeatCoord q) := -(u-y j)/(2*(s:ℝ)) *
    gaussianRealHeatKernel (s:ℝ) y (Function.update z j u)
  let E (u : ℝ) (y : HeatCoord q) := gaussianRealHeatKernel (s:ℝ) y (Function.update z j u) *
    ((u-y j)^2/(4*(s:ℝ)^2)-1/(2*(s:ℝ)))
  let K := heatNormalizingConstant q s * (1/(s:ℝ)+1/(2*(s:ℝ)))
  have M (t : ℝ) : Measurable (D t) :=
    (((measurable_const.sub (measurable_pi_apply j)).neg.div_const _).mul
      (gaussianRealHeatKernel_measurable_left (s:ℝ) _))
  have ME (t : ℝ) : Measurable (E t) :=
    (gaussianRealHeatKernel_measurable_left (s:ℝ) _).mul
      ((((measurable_const.sub (measurable_pi_apply j)).pow_const 2).div_const _).sub measurable_const)
  have D1 (u : ℝ) (y : HeatCoord q) : HasDerivAt (D · y) (E u y) u := by
    have hD (t : ℝ) : D t y = deriv
        (fun v ↦ gaussianRealHeatKernel (s:ℝ) y (Function.update z j v)) t := by
      simpa only [D,Function.update_idem,Function.update_self] using
        (gaussianRealHeatKernel_hasDerivAt_update hS y (Function.update z j t) j).deriv.symm
    simp_rw [hD]
    simpa only [E,Function.update_idem,Function.update_self] using
      gaussianRealHeatKernel_hasDerivAt_second hS y (Function.update z j u) j
  have ib : Integrable (D (z j)) μ := by
    let C := ((Real.sqrt (2 * Real.pi * (2 * (s : ℝ))))⁻¹ ^ q / (2 * (s : ℝ))) *
      (1 + 2 * (2 * (s : ℝ)))
    refine (integrable_const C).mono' (M _).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    simpa only [D,Function.update_eq_self,gaussianRealHeatKernel_agrees] using
      gaussianHeatDensity_derivative_uniform hs y z j
  have bb (u : ℝ) (y : HeatCoord q) : ‖E u y‖ ≤ K := by
    simpa only [K,E,Real.norm_eq_abs,Function.update_self] using
      gaussian_real_density_second_uniform hS y (Function.update z j u) j
  have w := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F:=D) (F':=E)
    (x₀:=z j) (ε:=1) (bound:=fun _ ↦ K) one_pos
    (Eventually.of_forall fun t ↦ (M t).aestronglyMeasurable) ib (ME _).aestronglyMeasurable
    (Eventually.of_forall fun y t _ ↦ bb t y) (integrable_const K)
    (Eventually.of_forall fun y t _ ↦ D1 t y)
  have RW (t : ℝ) : (∫ y, D t y ∂μ) =
      deriv (fun v ↦ observationDensity (gaussianHeatObservation s hs) μ (Function.update z j v)) t := by
    simpa only [D,gaussianRealHeatKernel_agrees,Function.update_self,Function.update_idem] using
      (gaussian_convolution_hasDerivAt_target hs μ (Function.update z j t) j).deriv.symm
  simpa only [RW,E,Function.update_eq_self,gaussianRealHeatKernel_agrees] using w.2

#print axioms gaussian_convolution_second_derivative
end
end WassersteinHarmonicMapUniqueness
