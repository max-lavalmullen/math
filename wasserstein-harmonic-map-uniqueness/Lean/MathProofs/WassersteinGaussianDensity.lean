import MathProofs.WassersteinDensityObservation
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi

/-! Exact heat transition density of covariance 2s I in finite Euclidean
coordinates. No assumption that the starting law has a density. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def gaussianHeatDensity (s : ℝ≥0) {q : ℕ} (p : (Fin q → ℝ) × (Fin q → ℝ)) : ℝ :=
  ∏ j : Fin q, gaussianPDFReal (p.1 j) (2 * s) (p.2 j)

theorem gaussianHeatDensity_measurable (s : ℝ≥0) (q : ℕ) :
    Measurable (gaussianHeatDensity (q := q) s) := by
  unfold gaussianHeatDensity
  apply Finset.measurable_prod
  intro j _
  simp only [gaussianPDFReal_def]
  fun_prop

theorem gaussianHeatDensity_pos {s : ℝ≥0} (hs : s ≠ 0) {q : ℕ}
    (p : (Fin q → ℝ) × (Fin q → ℝ)) : 0 < gaussianHeatDensity s p := by
  exact Finset.prod_pos (fun j _ ↦ gaussianPDFReal_pos _ _ _ (mul_ne_zero (by norm_num) hs))

theorem gaussianHeatDensity_nonneg (s : ℝ≥0) {q : ℕ} (p : (Fin q → ℝ) × (Fin q → ℝ)) :
    0 ≤ gaussianHeatDensity s p :=
  Finset.prod_nonneg (fun j _ ↦ gaussianPDFReal_nonneg _ _ _)

theorem gaussianHeatDensity_row_integrable (s : ℝ≥0) {q : ℕ} (y : Fin q → ℝ) :
    Integrable (fun z ↦ gaussianHeatDensity s (y,z)) volume := by
  rw [volume_pi]
  exact Integrable.fintype_prod (fun j ↦ integrable_gaussianPDFReal (y j) (2*s))

theorem gaussianHeatDensity_row_mass {s : ℝ≥0} (hs : s ≠ 0) {q : ℕ} (y : Fin q → ℝ) :
    (∫ z, gaussianHeatDensity s (y,z)) = 1 := by
  unfold gaussianHeatDensity
  change (∫ z : Fin q → ℝ, ∏ j, gaussianPDFReal (y j) (2*s) (z j)) = 1
  rw [integral_fintype_prod_volume_eq_prod (fun j ↦ gaussianPDFReal (y j) (2*s))]
  simp [integral_gaussianPDFReal_eq_one _ (mul_ne_zero (by norm_num : (2 : ℝ≥0) ≠ 0) hs)]

def gaussianHeatObservation {q : ℕ} (s : ℝ≥0) (hs : s ≠ 0) :
    ObservationDensity (Y := Fin q → ℝ) (volume : Measure (Fin q → ℝ)) where
  dens := gaussianHeatDensity s
  measurable_dens := gaussianHeatDensity_measurable s q
  nonneg_dens := gaussianHeatDensity_nonneg s
  integrable_row := gaussianHeatDensity_row_integrable s
  row_mass := gaussianHeatDensity_row_mass hs

theorem gaussianHeatDensity_symmetric (s : ℝ≥0) {q : ℕ} (y z : Fin q → ℝ) :
    gaussianHeatDensity s (y,z) = gaussianHeatDensity s (z,y) := by
  unfold gaussianHeatDensity
  apply Finset.prod_congr rfl
  intro j _
  change gaussianPDFReal (y j) (2*s) (z j) = gaussianPDFReal (z j) (2*s) (y j)
  simp only [gaussianPDFReal_def]
  have he : (z j - y j)^2 = (y j - z j)^2 := by ring
  rw [he]

theorem gaussianHeatDensity_uniform (s : ℝ≥0) {q : ℕ} (y z : Fin q → ℝ) :
    gaussianHeatDensity s (y,z) ≤
      (Real.sqrt (2 * Real.pi * (2 * (s : ℝ))))⁻¹ ^ q := by
  unfold gaussianHeatDensity
  have hcard : (Finset.univ : Finset (Fin q)).card = q := by simp
  conv_rhs => rw [← hcard, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)
  intro j _
  simp only [gaussianPDFReal_def, NNReal.coe_mul, NNReal.coe_ofNat, Prod.fst, Prod.snd]
  have h : Real.exp (-(z j - y j)^2 / (2 * (2 * (s : ℝ)))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  exact mul_le_of_le_one_right (by positivity) h

theorem gaussianMass_positive {s : ℝ≥0} (hs : s ≠ 0) {q : ℕ}
    (μ : Measure (Fin q → ℝ)) [IsProbabilityMeasure μ] (z : Fin q → ℝ) :
    0 < observationDensity (gaussianHeatObservation s hs) μ z := by
  have hme : Measurable (fun y ↦ gaussianHeatDensity s (y,z)) :=
    (gaussianHeatDensity_measurable s q).comp (measurable_id.prodMk measurable_const)
  have hi : Integrable (fun y ↦ gaussianHeatDensity s (y,z)) μ := by
    apply (integrable_const ((Real.sqrt (2 * Real.pi * (2 * (s : ℝ))))⁻¹ ^ q)).mono'
      hme.aestronglyMeasurable
    exact Eventually.of_forall (fun y ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (gaussianHeatDensity_nonneg s (y,z))]
      exact gaussianHeatDensity_uniform s y z)
  change 0 < ∫ y, gaussianHeatDensity s (y,z) ∂μ
  rw [integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun y ↦ gaussianHeatDensity_nonneg s (y,z)) hi]
  have hS : Function.support (fun y ↦ gaussianHeatDensity s (y,z)) = univ :=
    eq_univ_of_forall (fun y ↦ (gaussianHeatDensity_pos hs (y,z)).ne')
  rw [hS, measure_univ]
  exact zero_lt_one

#print axioms gaussianHeatDensity_row_mass
#print axioms gaussianMass_positive
end
end WassersteinHarmonicMapUniqueness
