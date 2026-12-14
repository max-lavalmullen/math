import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The classical divergence of the regularized spatial flux pairs
with a fixed test as the negative weak directional flux. -/
open MeasureTheory Set Filter Function
open scoped ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ}
local notation "Y" => (Fin q → ℝ)

theorem regularized_flux_compact_test_by_parts {f : Y → ℝ} (fs : ContDiff ℝ 1 f)
    (fc : HasCompactSupport f) {j : Y → Y} (js : ContDiff ℝ 1 j) :
    (∫ z, f z * (∑ i : Fin q, fderiv ℝ (fun x ↦ j x i) z (Pi.single i 1))) =
      -(∫ z, fderiv ℝ f z (j z)) := by
  let e (i : Fin q) : Y := Pi.single i 1
  have sc (i : Fin q) : ContDiff ℝ 1 (fun x ↦ j x i) :=
    (contDiff_apply ℝ ℝ i).comp js
  have cf := fs.continuous
  have cd := fs.continuous_fderiv le_rfl
  have iA (i : Fin q) : Integrable
      (fun z ↦ f z * fderiv ℝ (fun x ↦ j x i) z (e i)) volume :=
    (cf.mul (((sc i).continuous_fderiv le_rfl).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (fc.mul_right)
  have iB (i : Fin q) : Integrable (fun z ↦ fderiv ℝ f z (e i) * j z i) volume :=
    ((cd.clm_apply continuous_const).mul (sc i).continuous).integrable_of_hasCompactSupport
      ((fc.fderiv_apply ℝ (e i)).mul_right)
  have iC (i : Fin q) : Integrable (fun z ↦ f z * j z i) volume :=
    (cf.mul (sc i).continuous).integrable_of_hasCompactSupport (fc.mul_right)
  have parts (i : Fin q) :
      (∫ z, f z * fderiv ℝ (fun x ↦ j x i) z (e i)) =
        -(∫ z, fderiv ℝ f z (e i) * j z i) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (iB i) (iA i) (iC i)
      fs.differentiable_one (sc i).differentiable_one
  have expand (z : Y) : fderiv ℝ f z (j z) = ∑ i : Fin q, fderiv ℝ f z (e i) * j z i := by
    have vec : (∑ i : Fin q, j z i • e i) = j z := by
      ext k
      simp [e,Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
    calc
      fderiv ℝ f z (j z) = fderiv ℝ f z (∑ i : Fin q, j z i • e i) := congrArg _ vec.symm
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp [smul_eq_mul,mul_comm]
  change (∫ z, f z * ∑ i : Fin q, fderiv ℝ (fun x ↦ j x i) z (e i)) = _
  simp_rw [Finset.mul_sum,expand]
  rw [integral_finset_sum _ (fun i _ ↦ iA i),integral_finset_sum _ (fun i _ ↦ iB i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ parts i

#print axioms regularized_flux_compact_test_by_parts
end
end WassersteinHarmonicMapUniqueness
