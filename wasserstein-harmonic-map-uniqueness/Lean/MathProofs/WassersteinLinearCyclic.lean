import MathProofs.WassersteinCyclicPotential
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! A cyclically monotone *linear* tangent graph is symmetric. This uses
a bounded differentiable convex potential on a ball and symmetry of its
second derivative; no unproved Hessian symmetry is assumed. -/
open Set Filter Asymptotics
open scoped ENNReal NNReal Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem support_linear_hasFDerivAt (D : E →L[ℝ] E) {φ : E → ℝ} {S : Set E} (oS : IsOpen S)
    (h : ∀ x ∈ S, CouplingSupports φ x (D x)) {x : E} (hx : x ∈ S) :
    HasFDerivAt φ (innerSL ℝ (D x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε ep
  have se : ∀ᶠ z : E in 𝓝 0, x+z ∈ S := by
    apply (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
    simpa using oS.mem_nhds hx
  have small : ∀ᶠ z : E in 𝓝 0, ‖D z‖ ≤ ε :=
    (tendsto_order.1 (D.continuous.norm.continuousAt (x:=0))).2 ε
      (by simpa using ep) |>.mono (fun _ h ↦ h.le)
  filter_upwards [se,small] with z hz hz'
  rw [innerSL_apply,real_inner_comm z (D x)]
  have lower := h x hx (x+z)
  rw [show x+z-x = z by abel] at lower
  have upper := h (x+z) hz x
  rw [show x-(x+z) = -z by abel,inner_neg_left,map_add,inner_add_right] at upper
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ φ (x+z)-φ x-⟪z,D x⟫_ℝ)]
  have b := (real_inner_le_norm z (D z)).trans (mul_le_mul_of_nonneg_left hz' (norm_nonneg _))
  linarith

theorem linear_cyclic_symmetric (D : E →L[ℝ] E)
    (cyc : CyclicMonotoneCouplingSet (Set.range (fun x ↦ (x,D x)))) :
    ∀ v w, ⟪D v,w⟫_ℝ = ⟪v,D w⟫_ℝ := by
  let G := (fun x ↦ (x,D x)) '' Metric.ball 0 1
  have Gsub : G ⊆ Set.range (fun x ↦ (x,D x)) := by
    rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩
  have cg : CyclicMonotoneCouplingSet G :=
    fun p hp L hL ↦ cyc p (Gsub hp) L (fun q hq ↦ Gsub (hL q hq))
  have zG : G.Nonempty := ⟨_,mem_image_of_mem _ (Metric.mem_ball_self zero_lt_one)⟩
  obtain ⟨φ,_,_, sup⟩ := cyclic_support_potential cg zG ‖D‖₊ (by
    rintro _ ⟨x,hx,rfl⟩
    change ‖D x‖ ≤ ‖D‖
    exact (D.le_opNorm x).trans (by
      have H := (show dist x 0 < 1 from hx).le
      rw [dist_zero_right] at H
      nlinarith [norm_nonneg D]))
  have H : ∀ᶠ x : E in 𝓝 0, HasFDerivAt φ (innerSL ℝ (D x)) x := by
    filter_upwards [Metric.ball_mem_nhds (0:E) zero_lt_one] with x hx
    exact support_linear_hasFDerivAt D Metric.isOpen_ball
      (fun y hy ↦ sup _ (mem_image_of_mem _ hy)) hx
  let L : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp D
  intro v w
  have T := second_derivative_symmetric_of_eventually_of_real H L.hasFDerivAt v w
  change ⟪D v,w⟫_ℝ = ⟪D w,v⟫_ℝ at T
  exact T.trans (real_inner_comm v (D w))

theorem linear_cyclic_nonnegative (D : E →L[ℝ] E)
    (cyc : CyclicMonotoneCouplingSet (Set.range (fun x ↦ (x,D x)))) (v : E) :
    0 ≤ ⟪v,D v⟫_ℝ := by
  have H := cyc (0,D 0) (mem_range_self 0) [(v,D v)] (by
    intro q hq
    rw [List.mem_singleton.mp hq]
    exact mem_range_self v)
  simp only [cyclicPathScore,map_zero,inner_zero_right,zero_add,zero_sub,inner_neg_left,
    neg_nonpos] at H
  exact H

theorem linear_cyclic_positive_of_det_ne_zero [FiniteDimensional ℝ E] (D : E →L[ℝ] E)
    (cyc : CyclicMonotoneCouplingSet (Set.range (fun x ↦ (x,D x)))) (hD : D.det ≠ 0)
    (v : E) (hv : v ≠ 0) : 0 < ⟪v,D v⟫_ℝ := by
  have P := linear_cyclic_nonnegative D cyc
  have sy := linear_cyclic_symmetric D cyc
  by_contra! H
  have q0 : ⟪v,D v⟫_ℝ = 0 := le_antisymm H (P v)
  let w := D v
  have w0 : w ≠ 0 := by
    intro h
    apply hv
    apply (D.toContinuousLinearEquivOfDetNeZero hD).injective
    simpa using h
  have nonn (t : ℝ) :
      0 ≤ ⟪w,D w⟫_ℝ * (t*t) + (2*⟪w,D v⟫_ℝ)*t + 0 := by
    have H := P (t • w+v)
    simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,q0] at H
    have eq : ⟪v,D w⟫_ℝ = ⟪w,D v⟫_ℝ := (sy v w).symm.trans (real_inner_comm w (D v))
    rw [eq] at H
    linarith
  have H' := discrim_le_zero nonn
  unfold discrim at H'
  change (2*⟪w,w⟫_ℝ)^2-4*⟪w,D w⟫_ℝ*0 ≤ 0 at H'
  rw [real_inner_self_eq_norm_sq] at H'
  have pos := pow_pos (mul_pos (by norm_num : (0:ℝ)<2) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr w0))) 2
  nlinarith

#print axioms linear_cyclic_positive_of_det_ne_zero
#print axioms support_linear_hasFDerivAt
#print axioms linear_cyclic_symmetric
#print axioms linear_cyclic_nonnegative
end
end WassersteinHarmonicMapUniqueness
