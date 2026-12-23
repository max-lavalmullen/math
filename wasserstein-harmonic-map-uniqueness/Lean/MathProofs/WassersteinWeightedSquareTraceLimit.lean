import MathProofs.WassersteinBoundedFiberLp
import Mathlib.MeasureTheory.Function.L2Space

/-! Quadratic boundary flux pairings are continuous under strong L²
trace convergence and uniformly convergent bounded scalar coefficients. -/
open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {Z I : Type*} [MeasurableSpace Z] {μ : Measure Z}
local notation "U" => (Lp ℝ 2 μ)

def boundedScalarMultiplier (w : Z → ℝ) (m : AEStronglyMeasurable w μ) {B : ℝ}
    (bd : ∀ x, ‖w x‖ ≤ B) : U →L[ℝ] U :=
  boundedFiberLp (fun x => w x • ContinuousLinearMap.id ℝ ℝ)
    (fun f => m.mul (Lp.aestronglyMeasurable f))
    (fun x u => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (bd x) (norm_nonneg u)))

theorem boundedScalarMultiplier_ae (w : Z → ℝ) (m : AEStronglyMeasurable w μ) {B : ℝ}
    (bd : ∀ x, ‖w x‖ ≤ B) (a : U) :
    ⇑(boundedScalarMultiplier w m bd a) =ᵐ[μ] fun x => w x*a x := by
  unfold boundedScalarMultiplier
  exact boundedFiberLp_coe (fun x => w x • ContinuousLinearMap.id ℝ ℝ) _ _ a

theorem weighted_L2_inner_integral (w : Z → ℝ) (m : AEStronglyMeasurable w μ) {B : ℝ}
    (bd : ∀ x, ‖w x‖ ≤ B) (a b : U) :
    inner ℝ (boundedScalarMultiplier w m bd a) b = ∫ x, w x*a x*b x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [boundedScalarMultiplier_ae w m bd a] with x hx
  rw [hx,RCLike.inner_apply]
  simp [mul_comm]

theorem weighted_L2_inner_tendsto_fixed (w : Z → ℝ) (m : AEStronglyMeasurable w μ) {B : ℝ}
    (bd : ∀ x, ‖w x‖ ≤ B)
    {l : Filter I} {a b : I → U} {a0 b0 : U} (ta : Tendsto a l (𝓝 a0))
    (tb : Tendsto b l (𝓝 b0)) :
    Tendsto (fun t => ∫ x, w x*a t x*b t x ∂μ) l (𝓝 (∫ x, w x*a0 x*b0 x ∂μ)) := by
  simp_rw [← weighted_L2_inner_integral w m bd]
  exact (((boundedScalarMultiplier w m bd).continuous.tendsto a0).comp ta).inner (𝕜 := ℝ) tb

theorem weighted_L2_inner_bound (w : Z → ℝ) (m : AEStronglyMeasurable w μ) {B : ℝ}
    (bd : ∀ x, ‖w x‖ ≤ B) (a b : U) :
    ‖∫ x, w x*a x*b x ∂μ‖ ≤ B*‖a‖*‖b‖ := by
  rw [← weighted_L2_inner_integral w m bd]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [boundedScalarMultiplier_ae w m bd a] with x hx
  rw [hx]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (bd x) (norm_nonneg _))

#print axioms weighted_L2_inner_tendsto_fixed
#print axioms weighted_L2_inner_bound
end
end WassersteinHarmonicMapUniqueness
