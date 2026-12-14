import MathProofs.WassersteinGaussianDensity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Exact target-coordinate derivative of the Gaussian heat kernel and a
global integrable domination bound independent of the starting law. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianPDFReal_hasDerivAt_target (y : ℝ) {s : ℝ≥0} (hs : s ≠ 0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal y (2*s)) (-(x-y) / (2 * (s : ℝ)) *
      gaussianPDFReal y (2*s) x) x := by
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have h := (((hasDerivAt_id x).sub_const y).pow 2).neg.div_const (2 * (2 * (s : ℝ)))
  have h' := h.exp.const_mul (Real.sqrt (2 * Real.pi * (2 * (s : ℝ))))⁻¹
  simp only [gaussianPDFReal_def,NNReal.coe_mul,NNReal.coe_ofNat]
  convert h' using 1
  field_simp
  ring

theorem gaussianHeatDensity_hasDerivAt_target {s : ℝ≥0} (hs : s ≠ 0) {q : ℕ}
    (y z : Fin q → ℝ) (j : Fin q) :
    HasDerivAt (fun x ↦ gaussianHeatDensity s (y, Function.update z j x))
      (-(z j-y j) / (2 * (s : ℝ)) * gaussianHeatDensity s (y,z)) (z j) := by
  classical
  let C := ∏ i ∈ (Finset.univ : Finset (Fin q)).erase j, gaussianPDFReal (y i) (2*s) (z i)
  have hfactor (x : ℝ) : gaussianHeatDensity s (y,Function.update z j x) =
      C * gaussianPDFReal (y j) (2*s) x := by
    unfold gaussianHeatDensity
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      simp only [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    · simp
  simp_rw [hfactor]
  have hr := (gaussianPDFReal_hasDerivAt_target (y j) hs (z j)).const_mul C
  have he : gaussianHeatDensity s (y,z) = C * gaussianPDFReal (y j) (2*s) (z j) := by
    simpa only [Function.update_eq_self] using hfactor (z j)
  rw [he]
  convert hr using 1
  ring

theorem gaussian_scaled_displacement_bound (r : ℝ) {c : ℝ} (hc : 0 < c) :
    |r| * Real.exp (-(r^2/c)) ≤ 1+c := by
  by_cases hr : |r| ≤ 1
  · have he : Real.exp (-(r^2/c)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) hc.le))
    have h := mul_le_mul hr he (Real.exp_pos _).le (by norm_num : (0:ℝ) ≤ 1)
    linarith
  · have h2 : |r| ≤ r^2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg r, le_of_not_ge hr]
    have he : r^2 / c ≤ Real.exp (r^2/c) := by linarith [Real.add_one_le_exp (r^2/c)]
    have he' := mul_le_mul_of_nonneg_right he (Real.exp_pos (-(r^2/c))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at he'
    have he'' : r^2 * Real.exp (-(r^2/c)) ≤ c := by
      have eq : r^2 / c * Real.exp (-(r^2/c)) = (r^2 * Real.exp (-(r^2/c))) / c := by ring
      rw [eq, div_le_iff₀ hc, one_mul] at he'
      exact he'
    linarith [mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(r^2/c))).le]

#print axioms gaussianHeatDensity_hasDerivAt_target
#print axioms gaussian_scaled_displacement_bound
end
end WassersteinHarmonicMapUniqueness
