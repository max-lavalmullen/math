import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue

open Set Metric
open scoped ContDiff
namespace MathProofs.WassersteinQuadraticTangency

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem quadratic_residual_of_lipschitz_fderiv {g : E → ℝ} {S : Set E}
    (hS : Convex ℝ S) (hg : ∀ z ∈ S, DifferentiableAt ℝ g z)
    {L : NNReal} (hL : LipschitzOnWith L (fderiv ℝ g) S)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖g y-g x-fderiv ℝ g x (y-x)‖ ≤ (L:ℝ)*‖y-x‖^2 := by
  let F (z : E) := g z - fderiv ℝ g x z
  have hf (z : E) (hz : z ∈ segment ℝ x y) :
      HasFDerivWithinAt F (fderiv ℝ g z-fderiv ℝ g x) (segment ℝ x y) z :=
    ((hg z (hS.segment_subset hx hy hz)).hasFDerivAt.sub
      (fderiv ℝ g x).hasFDerivAt).hasFDerivWithinAt
  have hb (z : E) (hz : z ∈ segment ℝ x y) : ‖fderiv ℝ g z-fderiv ℝ g x‖ ≤ (L:ℝ)*‖y-x‖ := by
    have h := hL.dist_le_mul z (hS.segment_subset hx hy hz) x hx
    rw [dist_eq_norm,dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) L.coe_nonneg)
  have H := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le hf hb
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have he : F y-F x = g y-g x-fderiv ℝ g x (y-x) := by simp only [F,map_sub]; ring
  rw [he] at H
  simpa only [pow_two,mul_assoc] using H

theorem local_uniform_quadratic_residual_of_C2 {g : E → ℝ} (hg : ContDiff ℝ 2 g) (a : E) :
    ∃ r > (0:ℝ), ∃ M ≥ (0:ℝ), ∀ x ∈ ball a r, ∀ y ∈ ball a r,
      -(M*‖y-x‖^2) ≤ g y-g x-fderiv ℝ g x (y-x) := by
  have cs : ContDiffAt ℝ 1 (fderiv ℝ g) a := hg.contDiffAt.fderiv_right (by norm_num)
  obtain ⟨L,T,hT,hL⟩ := cs.exists_lipschitzOnWith
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hT
  refine ⟨r,hr,L,L.coe_nonneg,?_⟩
  intro x hx y hy
  have h := quadratic_residual_of_lipschitz_fderiv (convex_ball a r)
    (fun z _ => hg.differentiable (by norm_num) z) (hL.mono hsub) hx hy
  rw [Real.norm_eq_abs] at h
  linarith only [h,neg_le_abs (g y-g x-fderiv ℝ g x (y-x))]

#print axioms quadratic_residual_of_lipschitz_fderiv
#print axioms local_uniform_quadratic_residual_of_C2
end MathProofs.WassersteinQuadraticTangency
