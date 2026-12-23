import MathProofs.WassersteinGaussianPosteriorLaw
import MathProofs.WassersteinHeatLabelGradient
import MathProofs.WassersteinCommonLabelFlux

/-! Identify the actual heat label obtained by smoothing the first half
law with the posterior of the original Radon–Nikodym label. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem halfLaw_integral_real {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) : (∫ y,f y ∂halfLaw μ) = (1/2:ℝ)*(∫ y,f y ∂μ) := by
  rw [halfLaw,integral_smul_measure,smul_eq_mul]
  norm_num

theorem gaussianActualLabel_flux {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ ν : Measure (HeatCoord q)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : HeatCoord q → ℝ} (mg : Measurable g) (ig : Integrable g μ) (z : HeatCoord q) :
    observationFlux (gaussianHeatObservation s hs) (equalMixture μ ν)
        (fun y ↦ mixtureLabel μ ν y*g y) z =
      (1/2:ℝ)*observationFlux (gaussianHeatObservation s hs) μ g z := by
  let k := gaussianHeatObservation (q:=q) s hs
  let G (y : HeatCoord q) := gaussianHeatDensity s (y,z)
  let C := (Real.sqrt (2*Real.pi*(2*(s:ℝ))))⁻¹ ^ q
  have I : Integrable (fun y ↦ G y*g y) μ := by
    apply (ig.norm.const_mul C).mono'
      (((gaussianHeatDensity_measurable s q).comp (measurable_id.prodMk measurable_const)).mul mg).aestronglyMeasurable
    refine Eventually.of_forall fun y ↦ ?_
    change ‖G y*g y‖ ≤ C*‖g y‖
    rw [norm_mul,Real.norm_eq_abs (G y),abs_of_nonneg (gaussianHeatDensity_nonneg s (y,z))]
    exact mul_le_mul_of_nonneg_right (gaussianHeatDensity_uniform s y z) (norm_nonneg _)
  have E := (mixWeight_integral (halfLaw μ) (halfLaw ν)
    (I.smul_measure (c:=1/2) (by norm_num))).2
  change (∫ y,mixtureLabel μ ν y*(G y*g y) ∂equalMixture μ ν) = _ at E
  change (∫ y,G y*(mixtureLabel μ ν y*g y) ∂equalMixture μ ν) = _
  exact (integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)).trans (E.trans (halfLaw_integral_real μ (fun y ↦ G y*g y)))

theorem gaussianActualLabel_posterior {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ ν : Measure (HeatCoord q)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (z : HeatCoord q) :
    observationPredictor (gaussianHeatObservation s hs) (equalMixture μ ν) (mixtureLabel μ ν) z =
      (1/2:ℝ)*observationDensity (gaussianHeatObservation s hs) μ z /
        observationDensity (gaussianHeatObservation s hs) (equalMixture μ ν) z := by
  unfold observationPredictor
  congr 1
  have H := gaussianActualLabel_flux hs μ ν (g:=fun _ ↦ 1) measurable_const (integrable_const _) z
  simpa only [mul_one,observationFlux,observationDensity] using H

theorem gaussian_label_posterior_gradient_bounded {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]
    {h : HeatCoord q → ℝ} (mh : Measurable h) (hb : ∀ᵐ y ∂μ, 0 ≤ h y ∧ h y ≤ 1)
    {R : ℝ} (hu : ∀ᵐ y ∂μ, heatNormSq y ≤ R) (j : Fin q) (z : HeatCoord q) :
    |deriv (fun t ↦ observationPredictor (gaussianHeatObservation s hs) μ h
        (Function.update z j t)) (z j)| ≤ Real.sqrt R / (s:ℝ) := by
  let π := gaussianPosteriorLaw hs μ z
  letI : IsProbabilityMeasure π := gaussianPosteriorLaw_probability hs μ z
  let k := gaussianHeatObservation (q:=q) s hs
  have ac : π ≪ μ := withDensity_absolutelyContinuous μ _
  have bu : ∀ᵐ y ∂π, |y j| ≤ Real.sqrt R := ac.ae_le (hu.mono fun y hy ↦ by
    have hx : (y j)^2 ≤ R := (Finset.single_le_sum (fun i _ ↦ sq_nonneg (y i)) (Finset.mem_univ j)).trans hy
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hx)
  have bh : ∀ᵐ y ∂π, 0 ≤ h y ∧ h y ≤ 1 := ac.ae_le hb
  have bb : ∀ᵐ y ∂π, |h y*y j| ≤ Real.sqrt R := by
    filter_upwards [bh,bu] with y hy hY
    rw [abs_mul,abs_of_nonneg hy.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hy.2).trans hY
  have I {g : HeatCoord q → ℝ} (mb : ∀ᵐ y ∂π, |g y| ≤ Real.sqrt R) :
      |observationPredictor k μ g z| ≤ Real.sqrt R := by
    rw [← gaussianPosteriorLaw_integral hs μ z g,← Real.norm_eq_abs]
    have H := norm_integral_le_of_norm_le_const (μ:=π) (f:=g) (C:=Real.sqrt R)
      (by simpa only [Real.norm_eq_abs] using mb)
    simpa only [Measure.real,measure_univ,ENNReal.toReal_one,mul_one] using H
  have Y := I bu
  have G := I bb
  have a := gaussian_label_posterior_bounds hs μ mh hb z
  rw [(gaussian_label_posterior_hasDerivAt hs μ mh hb hu z j).deriv,abs_div]
  have sp : 0 < (s:ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hs
  rw [abs_of_pos (by positivity : 0 < 2*(s:ℝ))]
  apply (div_le_div_of_nonneg_right ?_ (by positivity : 0 ≤ 2*(s:ℝ))).trans_eq
    (show (2*Real.sqrt R)/(2*(s:ℝ)) = _ by field_simp; ring)
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg a.1]
  exact (add_le_add G ((mul_le_of_le_one_left (abs_nonneg _) a.2).trans Y)).trans_eq (by ring)

#print axioms gaussianActualLabel_flux
#print axioms gaussianActualLabel_posterior
#print axioms gaussian_label_posterior_gradient_bounded
end
end WassersteinHarmonicMapUniqueness
