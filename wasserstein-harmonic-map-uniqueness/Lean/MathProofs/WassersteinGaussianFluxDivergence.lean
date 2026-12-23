import MathProofs.WassersteinGaussianConvolutionHessian
import MathProofs.WassersteinGaussianWeakDensity

/-! The true weak source derivative of the heated density equals minus
the ambient divergence of the actual tilted heat flux. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def gaussianEffectiveFlux {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0) (μ : Measure (HeatCoord q))
    (v : HeatCoord q → HeatCoord q) (a : ℝ) (z : HeatCoord q) (j : Fin q) : ℝ :=
  observationFlux (gaussianHeatObservation s hs) μ (fun y ↦ v y j) z -
    a*deriv (fun t ↦ observationDensity (gaussianHeatObservation s hs) μ (Function.update z j t)) (z j)

theorem gaussianEffectiveFlux_derivative {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsFiniteMeasure μ]
    {v : HeatCoord q → HeatCoord q} (j : Fin q) (mV : Measurable (fun y ↦ v y j))
    (iV : Integrable (fun y ↦ v y j) μ) (a : ℝ) (z : HeatCoord q) :
    HasDerivAt (fun t ↦ gaussianEffectiveFlux hs μ v a (Function.update z j t) j)
      ((∫ y, (-(z j-y j)/(2*(s:ℝ))*gaussianHeatDensity s (y,z))*v y j ∂μ) -
        a*(∫ y, gaussianHeatDensity s (y,z) * ((z j-y j)^2/(4*(s:ℝ)^2)-1/(2*(s:ℝ))) ∂μ)) (z j) := by
  classical
  have H := (gaussian_weighted_flux_hasDerivAt hs μ mV iV z j).sub
    ((gaussian_convolution_second_derivative hs μ z j).const_mul a)
  simpa only [gaussianEffectiveFlux,Function.update_idem,Function.update_self] using H

theorem gaussianSourceDensityDeriv_eq_neg_div {d q : ℕ}
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ]
    {v : Fin d → Phase d q → Coord q} {τ : Coord d → ℝ}
    (i : Fin d) (x : Coord d) (hτ : 0 < τ x) (z : Coord q)
    (mV : ∀ j : Fin q, Measurable (fun y ↦ v i (x,y) j))
    (iV : ∀ j : Fin q, Integrable (fun y ↦ v i (x,y) j) (κ x)) :
    let s := Real.toNNReal (τ x)
    let hS : s ≠ 0 := (Real.toNNReal_pos.mpr hτ).ne'
    let a := fderiv ℝ τ x (Pi.single i 1)
    gaussianSourceDensityDeriv τ κ v i x z =
      -(∑ j, deriv (fun t ↦ gaussianEffectiveFlux hS (κ x)
        (fun y ↦ v i (x,y)) a (Function.update z j t) j) (z j)) := by
  intro s hS a
  let μ := κ x
  let U (j : Fin q) (y : HeatCoord q) := (-(z j-y j)/(2*(s:ℝ))*gaussianHeatDensity s (y,z))*v i (x,y) j
  let V (j : Fin q) (y : HeatCoord q) := gaussianHeatDensity s (y,z) *
    ((z j-y j)^2/(4*(s:ℝ)^2)-1/(2*(s:ℝ)))
  have eqt : (s:ℝ) = τ x := Real.coe_toNNReal _ hτ.le
  have hs : 0 < (s:ℝ) := by simpa only [eqt] using hτ
  let C := ((Real.sqrt (2 * Real.pi * (2 * (s : ℝ))))⁻¹ ^ q / (2 * (s : ℝ))) * (1 + 2 * (2 * (s : ℝ)))
  have mG : Measurable (fun y : HeatCoord q ↦ gaussianHeatDensity s (y,z)) :=
    (gaussianHeatDensity_measurable s q).comp (measurable_id.prodMk measurable_const)
  have uI (j : Fin q) : Integrable (U j) μ := by
    refine ((iV j).norm.const_mul C).mono'
      ((((measurable_const.sub (measurable_pi_apply j)).neg.div_const _).mul mG).mul (mV j)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    change ‖(-(z j-y j)/(2*(s:ℝ))*gaussianHeatDensity s (y,z))*v i (x,y) j‖ ≤ C*‖v i (x,y) j‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (gaussianHeatDensity_derivative_uniform hS y z j) (norm_nonneg _)
  have vI (j : Fin q) : Integrable (V j) μ := by
    refine (integrable_const (heatNormalizingConstant q s * (1/(s:ℝ)+1/(2*(s:ℝ))))).mono'
      (mG.mul (((measurable_const.sub (measurable_pi_apply j)).pow_const 2).div_const _ |>.sub measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    simpa only [V,gaussianRealHeatKernel_agrees,Real.norm_eq_abs] using gaussian_real_density_second_uniform hs y z j
  have DIV (j : Fin q) :
      deriv (fun t ↦ gaussianEffectiveFlux hS μ (fun y ↦ v i (x,y)) a (Function.update z j t) j) (z j) =
      (∫ y, U j y ∂μ)-a*(∫ y, V j y ∂μ) :=
    (gaussianEffectiveFlux_derivative hS μ j (mV j) (iV j) a z).deriv
  have UI : Integrable (fun y ↦ ∑ j,U j y) μ :=
    integrable_finset_sum Finset.univ (fun j _ ↦ uI j)
  have VI : Integrable (fun y ↦ ∑ j,V j y) μ :=
    integrable_finset_sum Finset.univ (fun j _ ↦ vI j)
  have ES : (∑ j, ((∫ y, U j y ∂μ)-a*(∫ y, V j y ∂μ))) =
      ∫ y, (∑ j,U j y)-a*(∑ j,V j y) ∂μ := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,← integral_finset_sum _ (fun j _ ↦ uI j),
      ← integral_finset_sum _ (fun j _ ↦ vI j),← integral_const_mul]
    exact (integral_sub UI (VI.const_mul a)).symm
  change gaussianSourceDensityDeriv τ κ v i x z = -(∑ j, deriv
    (fun t ↦ gaussianEffectiveFlux hS μ (fun y ↦ v i (x,y)) a (Function.update z j t) j) (z j))
  simp_rw [DIV]
  rw [ES,← integral_neg]
  unfold gaussianSourceDensityDeriv
  apply integral_congr_ae
  exact Eventually.of_forall fun y ↦ by
    change gaussianRealHeatKernel (τ x) y z *
      (a*gaussianKernelTimeFactor (τ x) y z+gaussianKernelLatentFactor (τ x) y z (v i (x,y))) =
      -( (∑ j,U j y) - a*(∑ j,V j y))
    have hK : gaussianRealHeatKernel (τ x) y z = gaussianHeatDensity s (y,z) := by
      rw [← eqt,gaussianRealHeatKernel_agrees]
    rw [hK,← eqt]
    dsimp only [gaussianKernelTimeFactor,gaussianKernelLatentFactor,U,V]
    rw [← Finset.mul_sum,Finset.sum_sub_distrib, ← Finset.sum_div,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have E : (∑ j : Fin q, -(z j-y j)/(2*(s:ℝ))*gaussianHeatDensity s (y,z)*v i (x,y) j) =
        -(gaussianHeatDensity s (y,z)*((∑ j,(z j-y j)*v i (x,y) j)/(2*(s:ℝ)))) := by
      rw [Finset.sum_div,Finset.mul_sum,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [E]
    ring

#print axioms gaussianEffectiveFlux_derivative
#print axioms gaussianSourceDensityDeriv_eq_neg_div
end
end WassersteinHarmonicMapUniqueness
