import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The velocity on a pushed phase law is the adjoint of pullback, an
actual L² function on that law. This avoids postulating a disintegrated
conditional velocity. -/
open MeasureTheory Filter
open scoped ENNReal InnerProductSpace RealInnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {S : A → B} (hS : MeasurePreserving S μ ν)

def velocityPullback : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ S hS).toContinuousLinearMap

def velocityPushforward : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν :=
  (velocityPullback hS).adjoint

@[simp] theorem velocityPullback_norm (g : Lp ℝ 2 ν) : ‖velocityPullback hS g‖ = ‖g‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ S hS).norm_map g

theorem velocityPushforward_pairing (g : Lp ℝ 2 ν) (v : Lp ℝ 2 μ) :
    (∫ z, g z * velocityPushforward hS v z ∂ν) = ∫ x, g (S x) * v x ∂μ := by
  have h := (velocityPullback hS).adjoint_inner_right g v
  change inner ℝ g (velocityPushforward hS v) = inner ℝ (velocityPullback hS g) v at h
  rw [L2.inner_def, L2.inner_def] at h
  simp only [RCLike.inner_apply, conj_trivial] at h
  calc
    _ = (∫ z, velocityPushforward hS v z * g z ∂ν) := integral_congr_ae (Eventually.of_forall fun z ↦ mul_comm _ _)
    _ = _ := h.trans ?_
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving g hS] with x hx
  change velocityPullback hS g x = g (S x) at hx
  rw [hx,mul_comm]

theorem velocityPushforward_projection (v : Lp ℝ 2 μ) :
    ‖v - velocityPullback hS (velocityPushforward hS v)‖^2 =
      ‖v‖^2 - ‖velocityPushforward hS v‖^2 := by
  let w := velocityPushforward hS v
  have h := (velocityPullback hS).adjoint_inner_right w v
  change inner ℝ w w = inner ℝ (velocityPullback hS w) v at h
  change ‖v - velocityPullback hS w‖^2 = ‖v‖^2 - ‖w‖^2
  have h' : inner ℝ v (velocityPullback hS w) = ‖w‖^2 := by
    calc
      _ = inner ℝ (velocityPullback hS w) v := real_inner_comm _ _
      _ = inner ℝ w w := h.symm
      _ = ‖w‖^2 := real_inner_self_eq_norm_sq w
  rw [norm_sub_sq_real, velocityPullback_norm, h']
  ring

theorem velocityPushforward_norm_sq_le (v : Lp ℝ 2 μ) :
    ‖velocityPushforward hS v‖^2 ≤ ‖v‖^2 := by
  have H := velocityPushforward_projection hS v
  exact sub_nonneg.mp (H ▸ sq_nonneg _)


/-- The lost kinetic action is the projection defect of the old velocity.
The cross term in the two *projected* terms is retained. -/
theorem velocityPushforward_norm_sq_split (v r : Lp ℝ 2 μ) :
    ‖velocityPushforward hS (v+r)‖^2 =
      ‖v‖^2 - ‖v-velocityPullback hS (velocityPushforward hS v)‖^2 +
      2 * inner ℝ (velocityPushforward hS v) (velocityPushforward hS r) +
      ‖velocityPushforward hS r‖^2 := by
  change ‖(velocityPushforward hS) (v+r)‖^2 = _
  rw [map_add, norm_add_sq_real, velocityPushforward_projection]
  ring

#print axioms velocityPushforward_norm_sq_split

#print axioms velocityPushforward_pairing
#print axioms velocityPushforward_projection
end
end WassersteinHarmonicMapUniqueness
