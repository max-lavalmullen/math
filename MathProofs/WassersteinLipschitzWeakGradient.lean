import MathProofs.WassersteinJointSobolevDensity
import Mathlib.Analysis.Calculus.Rademacher

/-! A compactly supported Lipschitz lift, not necessarily smooth,
has the actual weak gradient and lies in the ambient L² graph. -/
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem gradient_measurable (f : E → ℝ) : Measurable (gradient f) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ f)

theorem gradient_norm_le_lipschitz {f : E → ℝ} {K : ℝ≥0} (h : LipschitzWith K f) (x : E) :
    ‖gradient f x‖ ≤ (K:ℝ) := by
  change ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitz ℝ h

theorem globalWeakGradient_of_lipschitz {f : E → ℝ} {K : ℝ≥0} (h : LipschitzWith K f) :
    globalWeakGradient f (gradient f) := by
  intro z ψ hψ hψc _
  obtain ⟨C,hC⟩ := (hψ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hψc.fderiv ℝ)
  have C₀ : 0 ≤ C := (norm_nonneg (fderiv ℝ ψ 0)).trans (hC _)
  have lip : LipschitzWith ⟨C,C₀⟩ ψ :=
    lipschitzWith_of_nnnorm_fderiv_le (hψ.differentiable (by simp)) hC
  have I := h.integral_lineDeriv_mul_eq (μ := ℒ) lip hψc z
  have ae : ∀ᵐ x ∂ℒ, lineDeriv ℝ f x z = inner ℝ (gradient f x) z := by
    filter_upwards [h.ae_differentiableAt (μ := ℒ)] with x hx
    rw [gradient_inner_eq_fderiv, hx.lineDeriv_eq_fderiv]
  have J : (∫ x, lineDeriv ℝ f x z * ψ x) =
      ∫ x, directionGrad (gradient f) z x * ψ x :=
    integral_congr_ae (ae.mono fun x hx ↦ by simp only [hx,directionGrad])
  have R : (∫ x, lineDeriv ℝ ψ x (-z) * f x) =
      -(∫ x, f x * fderiv ℝ ψ x z) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by
      change lineDeriv ℝ ψ x (-z) * f x = -(f x * fderiv ℝ ψ x z)
      rw [((hψ.differentiable (by simp)) x).lineDeriv_eq_fderiv, map_neg]
      ring
  rw [J,R] at I
  change (∫ x, f x * fderiv ℝ ψ x z) = -(∫ x, directionGrad (gradient f) z x * ψ x)
  linarith only [I]

theorem compact_lipschitz_gradient_memLp {f : E → ℝ} {K : ℝ≥0}
    (h : LipschitzWith K f) (hc : HasCompactSupport f) :
    MemLp (gradient f) 2 ℒ := by
  have hcG : HasCompactSupport (gradient f) :=
    (hc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ E).symm) (map_zero _)
  let S := tsupport (gradient f)
  have hs : MeasurableSet S := hcG.isCompact.measurableSet
  haveI : IsFiniteMeasure ((ℒ).restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hcG.isCompact.measure_lt_top⟩
  have m : MemLp (gradient f) 2 ((ℒ).restrict S) :=
    MemLp.of_bound (gradient_measurable f).aestronglyMeasurable (K:ℝ)
      (Eventually.of_forall (gradient_norm_le_lipschitz h))
  have M := (memLp_indicator_iff_restrict hs).2 m
  have eq : S.indicator (gradient f) = gradient f := by
    apply indicator_eq_self.mpr
    exact subset_tsupport _
  simpa only [eq] using M

theorem ambient_graph_mem_of_compact_lipschitz {f : E → ℝ} {K : ℝ≥0}
    (h : LipschitzWith K f) (hc : HasCompactSupport f) :
    ((h.continuous.memLp_of_hasCompactSupport hc).toLp f,
      (compact_lipschitz_gradient_memLp h hc).toLp (gradient f)) ∈
        zeroDirichletGraph (Set.univ : Set E) :=
  ambient_graph_mem_of_compact_global_weak (h.continuous.memLp_of_hasCompactSupport hc)
    (compact_lipschitz_gradient_memLp h hc) hc (globalWeakGradient_of_lipschitz h)

#print axioms gradient_measurable
#print axioms globalWeakGradient_of_lipschitz
#print axioms compact_lipschitz_gradient_memLp
#print axioms ambient_graph_mem_of_compact_lipschitz
end
end WassersteinHarmonicMapUniqueness
