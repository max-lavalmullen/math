import MathProofs.WassersteinWeightedSquareTraceLimit
import Mathlib.Analysis.Normed.Group.Continuity

/-! Trace products tolerate uniformly moving bounded coefficients, as
needed for smooth cutoffs sampled at positive heights. -/
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {Z I : Type*} [MeasurableSpace Z] {μ : Measure Z}
local notation "U" => (Lp ℝ 2 μ)

theorem weighted_L2_product_integrable (w : Z → ℝ)
    (m : AEStronglyMeasurable w μ) {B : ℝ} (bd : ∀ x, ‖w x‖ ≤ B) (a b : U) :
    Integrable (fun x => w x*a x*b x) μ := by
  refine (L2.integrable_inner (𝕜:=ℝ) (boundedScalarMultiplier w m bd a) b).congr ?_
  filter_upwards [boundedScalarMultiplier_ae w m bd a] with x hx
  rw [hx,RCLike.inner_apply]
  simp [mul_comm]

theorem weighted_L2_inner_tendsto_moving {l : Filter I} {a b : I → U} {a0 b0 : U}
    (ta : Tendsto a l (𝓝 a0)) (tb : Tendsto b l (𝓝 b0))
    {w : I → Z → ℝ} {w0 : Z → ℝ} {B : ℝ} {δ : I → ℝ}
    (m0 : AEStronglyMeasurable w0 μ) (b0w : ∀ x, ‖w0 x‖ ≤ B)
    (m : ∀ t, AEStronglyMeasurable (w t) μ) (d0 : Tendsto δ l (𝓝 0))
    (dif : ∀ᶠ t in l, ∀ x, ‖w t x - w0 x‖ ≤ δ t) :
    Tendsto (fun t => ∫ x, w t x*a t x*b t x ∂μ) l (𝓝 (∫ x, w0 x*a0 x*b0 x ∂μ)) := by
  let A (t : I) := ∫ x, w0 x*a t x*b t x ∂μ
  let D (t : I) := ∫ x, (w t x-w0 x)*a t x*b t x ∂μ
  have ha : Tendsto A l (𝓝 (∫ x, w0 x*a0 x*b0 x ∂μ)) :=
    weighted_L2_inner_tendsto_fixed w0 m0 b0w ta tb
  have hlimit : Tendsto (fun t => δ t*‖a t‖*‖b t‖) l (𝓝 0) := by
    simpa only [zero_mul] using (d0.mul ta.norm).mul tb.norm
  have dD : Tendsto D l (𝓝 0) :=
    squeeze_zero_norm' (dif.mono fun t ht =>
      weighted_L2_inner_bound (fun x => w t x-w0 x) ((m t).sub m0) ht (a t) (b t)) hlimit
  have he : (fun t => A t+D t) =ᶠ[l] (fun t => ∫ x, w t x*a t x*b t x ∂μ) := by
    filter_upwards [dif] with t ht
    have ai := weighted_L2_product_integrable w0 m0 b0w (a t) (b t)
    have di := weighted_L2_product_integrable (fun x => w t x-w0 x) ((m t).sub m0) ht (a t) (b t)
    change _ + _ = _
    rw [← integral_add ai di]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  simpa only [add_zero] using (ha.add dD).congr' he

#print axioms weighted_L2_inner_tendsto_moving
end
end WassersteinHarmonicMapUniqueness
