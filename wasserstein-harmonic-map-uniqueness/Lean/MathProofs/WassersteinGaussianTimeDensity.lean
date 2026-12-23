import MathProofs.WassersteinGaussianTimeEnvelope

/-! Differentiate the actual Gaussian convolution in real positive
time and obtain the exact Laplacian of its observed density. -/
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def realHeatDensity {q : ℕ} (μ : Measure (HeatCoord q)) (t : ℝ) (z : HeatCoord q) : ℝ :=
  ∫ y, gaussianRealHeatKernel t y z ∂μ

def realHeatDensityTimeDeriv {q : ℕ} (μ : Measure (HeatCoord q)) (t : ℝ) (z : HeatCoord q) : ℝ :=
  ∫ y, gaussianRealHeatTimeJet t y z ∂μ

theorem realHeatDensity_measurable {q : ℕ} (μ : Measure (HeatCoord q)) [IsFiniteMeasure μ] (t : ℝ) :
    Measurable (realHeatDensity μ t) :=
  (gaussianRealHeat_pair_measurable t).stronglyMeasurable.integral_prod_left'.measurable

theorem realHeatDensityTimeDeriv_measurable {q : ℕ} (μ : Measure (HeatCoord q)) [IsFiniteMeasure μ] (t : ℝ) :
    Measurable (realHeatDensityTimeDeriv μ t) :=
  (gaussianRealHeatTimeJet_right_measurable t).stronglyMeasurable.integral_prod_left'.measurable

theorem realHeatDensity_eq_observation {q : ℕ} (μ : Measure (HeatCoord q)) {t : ℝ} (ht : 0 < t)
    (z : HeatCoord q) :
    realHeatDensity μ t z =
      observationDensity (gaussianHeatObservation _ (Real.toNNReal_pos.mpr ht).ne') μ z := by
  unfold realHeatDensity observationDensity
  apply integral_congr_ae
  exact Eventually.of_forall fun y ↦ by
    change gaussianRealHeatKernel t y z = gaussianHeatDensity (Real.toNNReal t) (y,z)
    rw [← gaussianRealHeatKernel_agrees,Real.coe_toNNReal t ht.le]

theorem realHeatDensity_time_bounds {q : ℕ} (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]
    {R : ℝ} (hμ : ∀ᵐ y ∂μ, heatNormSq y ≤ R) {t : ℝ} (z : HeatCoord q)
    {P : HeatCoord q → ℝ} (PB : ∀ y, heatNormSq y ≤ R →
      |gaussianRealHeatKernel t y z| ≤ P z ∧ |gaussianRealHeatTimeJet t y z| ≤ P z) :
    |realHeatDensity μ t z| ≤ P z ∧ |realHeatDensityTimeDeriv μ t z| ≤ P z := by
  have bound {f : HeatCoord q → ℝ} (hf : ∀ᵐ y ∂μ, |f y| ≤ P z) :
      |∫ y,f y ∂μ| ≤ P z := by
    have A := norm_integral_le_of_norm_le_const (μ:=μ) (f:=f) (C:=P z) (by simpa only [Real.norm_eq_abs] using hf)
    simpa only [Measure.real,measure_univ,ENNReal.toReal_one,mul_one,Real.norm_eq_abs] using A
  exact ⟨bound (hμ.mono fun y hy ↦ (PB y hy).1),bound (hμ.mono fun y hy ↦ (PB y hy).2)⟩

theorem realHeatDensity_hasDerivAt_time {q : ℕ}
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0 ≤ R) (hμ : ∀ᵐ y ∂μ, heatNormSq y ≤ R) {t : ℝ} (ht : 0 < t) (z : HeatCoord q) :
    HasDerivAt (fun u ↦ realHeatDensity μ u z) (realHeatDensityTimeDeriv μ t z) t := by
  let a := t/2
  let b := 3*t/2
  obtain ⟨P,iP,P0,PB⟩ := gaussianRealHeat_time_uniform_envelope (q:=q)
    (a:=a) (b:=b) (by dsimp [a]; positivity) (by dsimp [a,b]; linarith) hR
  have interval (u : ℝ) (hu : u∈ball t (t/2)) : a ≤ u ∧ u ≤ b := by
    rw [mem_ball,Real.dist_eq,abs_lt] at hu
    dsimp [a,b]
    constructor <;> linarith [hu.1,hu.2]
  let F (u : ℝ) (y : HeatCoord q) := gaussianRealHeatKernel u y z
  let D (u : ℝ) (y : HeatCoord q) := gaussianRealHeatTimeJet u y z
  have IF : Integrable (F t) μ :=
    (integrable_const (P z)).mono' (gaussianRealHeatKernel_measurable_left t z).aestronglyMeasurable
      (hμ.mono fun y hy ↦ by
        exact (PB (show a ≤ t by dsimp [a]; linarith) (show t ≤ b by dsimp [b]; linarith) y z hy).1)
  have bd : ∀ᵐ y ∂μ, ∀ u ∈ ball t (t/2), ‖D u y‖ ≤ P z :=
    hμ.mono fun y hy u hu ↦ (PB (interval u hu).1 (interval u hu).2 y z hy).2
  have der : ∀ᵐ y ∂μ, ∀ u ∈ ball t (t/2), HasDerivAt (fun u ↦ F u y) (D u y) u := by
    exact Eventually.of_forall fun y u hu ↦ gaussianRealHeatKernel_hasDerivAt_time
      ((half_pos ht).trans_le (interval u hu).1) y z
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=F) (F':=D)
    (x₀:=t) (ε:=t/2) (bound:=fun _ ↦ P z) (half_pos ht)
    (Eventually.of_forall fun u ↦ (gaussianRealHeatKernel_measurable_left u z).aestronglyMeasurable)
    IF (gaussianRealHeatTimeJet_left_measurable t z).aestronglyMeasurable bd (integrable_const _) der).2

theorem realHeatDensityTimeDeriv_eq_laplacian {q : ℕ} (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (z : HeatCoord q) :
    realHeatDensityTimeDeriv μ t z =
      ∑ j, deriv (fun u ↦ deriv (fun w ↦ realHeatDensity μ t (Function.update z j w)) u) (z j) := by
  let ss := Real.toNNReal t
  have hs : ss ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  have ES : (ss:ℝ)=t := Real.coe_toNNReal t ht.le
  let k := gaussianHeatObservation (q:=q) ss hs
  have eqR : realHeatDensity μ t = observationDensity k μ :=
    funext fun u ↦ realHeatDensity_eq_observation μ ht u
  have term (j : Fin q) :
      deriv (fun u ↦ deriv (fun w ↦ realHeatDensity μ t (Function.update z j w)) u) (z j) =
        ∫ y, gaussianRealHeatKernel t y z * ((z j-y j)^2/(4*t^2)-1/(2*t)) ∂μ := by
    rw [eqR]
    simpa only [← gaussianRealHeatKernel_agrees,ES] using (gaussian_convolution_second_derivative hs μ z j).deriv
  have mi (j : Fin q) : Integrable (fun y ↦ gaussianRealHeatKernel t y z*
      ((z j-y j)^2/(4*t^2)-1/(2*t))) μ := by
    apply (integrable_const (heatNormalizingConstant q t*(1/t+1/(2*t)))).mono'
      ((gaussianRealHeatKernel_measurable_left t z).mul
        ((((measurable_const.sub (measurable_pi_apply j)).pow_const 2).div_const _).sub measurable_const)).aestronglyMeasurable
    exact Eventually.of_forall fun y ↦ gaussian_real_density_second_uniform ht y z j
  simp_rw [term]
  rw [← integral_finset_sum (μ:=μ) Finset.univ
    (f:=fun j y ↦ gaussianRealHeatKernel t y z*((z j-y j)^2/(4*t^2)-1/(2*t))) (fun j _ ↦ mi j)]
  unfold realHeatDensityTimeDeriv
  apply integral_congr_ae
  exact Eventually.of_forall fun y ↦ by
    have h := gaussianRealHeatKernel_classical_heat ht y z
    rw [(gaussianRealHeatKernel_hasDerivAt_time ht y z).deriv] at h
    simpa only [gaussianRealHeatTimeJet,gaussianKernelTimeFactor,
      (gaussianRealHeatKernel_hasDerivAt_second ht y z _).deriv] using h

#print axioms realHeatDensity_hasDerivAt_time
#print axioms realHeatDensityTimeDeriv_eq_laplacian
end
end WassersteinHarmonicMapUniqueness
