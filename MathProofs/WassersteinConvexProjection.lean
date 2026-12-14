import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-! Nearest-point projection onto the nonempty closed convex Euclidean
target, in the Hilbert norm used by the kinetic action. -/
open Set
open scoped RealInnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : Set E}

def convexTargetProjection (hn : D.Nonempty) (hc : IsComplete D) (hD : Convex ℝ D) (x : E) : E :=
  Classical.choose (exists_norm_eq_iInf_of_complete_convex hn hc hD x)

theorem convexTargetProjection_mem (hn : D.Nonempty) (hc : IsComplete D) (hD : Convex ℝ D)
    (x : E) : convexTargetProjection hn hc hD x ∈ D :=
  (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex hn hc hD x)).1

theorem convexTargetProjection_variational (hn : D.Nonempty) (hc : IsComplete D)
    (hD : Convex ℝ D) (x : E) {y : E} (hy : y ∈ D) :
    inner ℝ (x-convexTargetProjection hn hc hD x) (y-convexTargetProjection hn hc hD x) ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hD (convexTargetProjection_mem hn hc hD x)).1
    (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex hn hc hD x)).2 y hy

theorem convexTargetProjection_on_set (hn : D.Nonempty) (hc : IsComplete D)
    (hD : Convex ℝ D) {x : E} (hx : x ∈ D) : convexTargetProjection hn hc hD x = x := by
  have H := convexTargetProjection_variational hn hc hD x hx
  rw [real_inner_self_eq_norm_sq] at H
  have K : ‖x-convexTargetProjection hn hc hD x‖ = 0 := by
    nlinarith [norm_nonneg (x-convexTargetProjection hn hc hD x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp K)).symm

theorem convexTargetProjection_firm (hn : D.Nonempty) (hc : IsComplete D)
    (hD : Convex ℝ D) (x y : E) :
    ‖convexTargetProjection hn hc hD x - convexTargetProjection hn hc hD y‖^2 ≤
      inner ℝ (x-y) (convexTargetProjection hn hc hD x - convexTargetProjection hn hc hD y) := by
  let p := convexTargetProjection hn hc hD x
  let q := convexTargetProjection hn hc hD y
  have A : inner ℝ (x-p) (q-p) ≤ 0 :=
    convexTargetProjection_variational hn hc hD x (convexTargetProjection_mem hn hc hD y)
  have B : inner ℝ (y-q) (p-q) ≤ 0 :=
    convexTargetProjection_variational hn hc hD y (convexTargetProjection_mem hn hc hD x)
  rw [show q-p = -(p-q) by abel, inner_neg_right] at A
  change ‖p-q‖^2 ≤ inner ℝ (x-y) (p-q)
  have k : x-y = (x-p) - (y-q) + (p-q) := by abel
  rw [k,inner_add_left,inner_sub_left,real_inner_self_eq_norm_sq]
  linarith

theorem convexTargetProjection_lipschitz (hn : D.Nonempty) (hc : IsComplete D)
    (hD : Convex ℝ D) : LipschitzWith 1 (convexTargetProjection hn hc hD) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  let P := convexTargetProjection hn hc hD
  have H := (convexTargetProjection_firm hn hc hD x y).trans
    (real_inner_le_norm (x-y) (P x-P y))
  by_cases h : ‖P x-P y‖ = 0
  · change ‖P x-P y‖ ≤ ‖x-y‖
    rw [h]; exact norm_nonneg _
  · change ‖P x-P y‖ ≤ ‖x-y‖
    exact le_of_mul_le_mul_right (by simpa only [pow_two] using H)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))

#print axioms convexTargetProjection_lipschitz
end
end WassersteinHarmonicMapUniqueness
