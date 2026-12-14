import MathProofs.WassersteinEuclideanDirichletGraph
import MathProofs.WassersteinWeakDerivativeL2Algebra
import Mathlib.MeasureTheory.Function.L2Space

/-! Division by the smooth strictly positive vertical coefficient is
legitimate in the weak equation when it is constant along the vertical
direction. The estimate uses only an upper bound on its reciprocal. -/
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem weakNormalDerivative_divide_nonvanishing
    {U : Set E} {b W S : E → ℝ} (n : E)
    (mw : MemLp W 2 ℒ) (ms : MemLp S 2 ℒ)
    (w : weakDirectionalDerivative ℒ U n W S)
    {a : E → ℝ} (asm : ContDiff ℝ ∞ a) (an : ∀ x, 1 ≤ a x)
    (az : ∀ x, fderiv ℝ a x n = 0) (eq : W =ᵐ[ℒ] (fun x => a x*b x)) :
    MemLp (fun x => S x/a x) 2 ℒ ∧
      weakDirectionalDerivative ℒ U n b (fun x => S x/a x) := by
  let c (x : E) := (a x)⁻¹
  have anz (x : E) : a x ≠ 0 := (lt_of_lt_of_le zero_lt_one (an x)).ne'
  have cs : ContDiff ℝ ∞ c := asm.inv anz
  have cz (x : E) : fderiv ℝ c x n = 0 := by
    change fderiv ℝ ((fun y : ℝ => y⁻¹) ∘ a) x n = 0
    rw [fderiv_comp x (differentiableAt_inv (anz x)) (asm.differentiable (by simp) x),
      ContinuousLinearMap.comp_apply,az x,map_zero]
  have inter : weakDirectionalDerivative ℒ U n (fun x => c x*W x)
      (fun x => c x*S x + fderiv ℝ c x n * W x) :=
    weakDirectionalDerivative_smooth_multiplier (mw.locallyIntegrable (by norm_num))
      (ms.locallyIntegrable (by norm_num)) w cs
  have ee : (fun x => c x*W x) =ᵐ[ℒ] b := by
    filter_upwards [eq] with x hx
    rw [hx,← mul_assoc]
    exact (show (a x)⁻¹ * a x * b x = b x by rw [inv_mul_cancel₀ (anz x),one_mul])
  have dd (x : E) : c x*S x + fderiv ℝ c x n*W x = S x/a x := by
    rw [cz x,zero_mul,add_zero,div_eq_mul_inv]
    exact mul_comm _ _
  have cs1 (x : E) : ‖c x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (le_trans zero_le_one (an x)))]
    exact inv_le_one_of_one_le₀ (an x)
  have hm : MemLp (fun x => c x * S x) 2 ℒ :=
    ms.of_le_mul (cs.continuous.aestronglyMeasurable.mul ms.aestronglyMeasurable)
      (Eventually.of_forall fun x => (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (cs1 x) (norm_nonneg _)))
  constructor
  · simpa only [div_eq_mul_inv,mul_comm] using hm
  · exact weakDerivative_congr_ambient_ae ee (Eventually.of_forall dd) inter

#print axioms weakNormalDerivative_divide_nonvanishing
end
end WassersteinHarmonicMapUniqueness
