import MathProofs.WassersteinSphereCapGeometry
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.MetricSpace.IsometricSMul

open MeasureTheory Set
open scoped InnerProductSpace Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 500000
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} [Fact (Module.finrank ℝ F = n+1)]
local notation "H[" e "]" => (ℝ ∙ e)ᗮ

theorem sphere_cap_surface_mass_lt_top (e : F) (e1 : ‖e‖ = 1) {R : ℝ} (R0 : 0 < R) :
    (μH[n] : Measure F) (Metric.sphere 0 R ∩ {x | R/2 ≤ ⟪e,x⟫_ℝ}) < ⊤ := by
  have e0 : e ≠ 0 := by intro h; simp [h] at e1
  have dim : Module.finrank ℝ H[e] = n := Submodule.finrank_orthogonal_span_singleton e0
  have fin : (μH[n] : Measure H[e]) (sphereCapDomain e R) < ⊤ := by
    rw [← dim]
    exact (sphereCapDomain_isCompact e R).measure_lt_top
  have bound := (sphereCapGraph_lipschitzOn e e1 R0).hausdorffMeasure_image_le
    (show 0 ≤ (n:ℝ) by positivity)
  refine (measure_mono (sphere_cap_graph_covers e e1 R0)).trans_lt (bound.trans_lt ?_)
  exact ENNReal.mul_lt_top (by simp [ENNReal.rpow_natCast]) fin

theorem centered_sphere_surface_mass_lt_top {R : ℝ} (R0 : 0 < R) :
    (μH[n] : Measure F) (Metric.sphere 0 R) < ⊤ := by
  classical
  let S := Metric.sphere (0:F) R
  let e (p : S) : F := R⁻¹ • (p:F)
  have pR (p : S) : ‖(p:F)‖ = R := by
    simpa only [Metric.mem_sphere,dist_zero_right] using (show (p:F) ∈ Metric.sphere 0 R from p.property)
  have e1 (p : S) : ‖e p‖ = 1 := by
    rw [show ‖e p‖ = ‖R⁻¹ • (p:F)‖ from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr R0.le),
      pR,inv_mul_cancel₀ R0.ne']
  have ep (p : S) : ⟪e p,(p:F)⟫_ℝ = R := by
    change ⟪R⁻¹ • (p:F),(p:F)⟫_ℝ = R
    rw [real_inner_smul_left,real_inner_self_eq_norm_mul_norm,pR,← mul_assoc,inv_mul_cancel₀ R0.ne',one_mul]
  let U (p : S) : Set F := {x | R/2 < ⟪e p,x⟫_ℝ}
  let C (p : S) : Set F := S ∩ {x | R/2 ≤ ⟪e p,x⟫_ℝ}
  have Uo (p : S) : IsOpen (U p) := isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have cover : S ⊆ ⋃ p : S, U p := by
    intro x hx
    refine mem_iUnion_of_mem (⟨x,hx⟩ : S) ?_
    change R/2 < ⟪e ⟨x,hx⟩,x⟫_ℝ
    rw [show ⟪e ⟨x,hx⟩,x⟫_ℝ = R from ep ⟨x,hx⟩]
    linarith
  have SC : IsCompact S := isCompact_sphere _ _
  obtain ⟨I,hI⟩ := SC.elim_finite_subcover U Uo cover
  have Q : S ⊆ ⋃ p ∈ I, C p := by
    intro x hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hI hx)
    obtain ⟨hpi,hP⟩ := mem_iUnion.mp hp
    exact mem_iUnion_of_mem p (mem_iUnion_of_mem hpi
      ⟨hx, (show R/2 < ⟪e p,x⟫_ℝ from hP).le⟩)
  refine ((measure_mono Q).trans (measure_biUnion_finset_le I C)).trans_lt
    (ENNReal.sum_lt_top.mpr fun p _ ↦ ?_)
  exact sphere_cap_surface_mass_lt_top (e p) (e1 p) R0

theorem centered_sphere_surface_mass_pos (e : F) (e1 : ‖e‖ = 1) {R : ℝ} (R0 : 0 < R) :
    0 < (μH[n] : Measure F) (Metric.sphere 0 R) := by
  have e0 : e ≠ 0 := by intro h; simp [h] at e1
  have dim : Module.finrank ℝ H[e] = n := Submodule.finrank_orthogonal_span_singleton e0
  have P : 0 < (μH[n] : Measure H[e]) (Metric.ball 0 R) := by
    rw [← dim]
    exact Metric.isOpen_ball.measure_pos _ ⟨0,Metric.mem_ball_self R0⟩
  have L := (ℝ ∙ e)ᗮ.lipschitzWith_orthogonalProjection.hausdorffMeasure_image_le
    (show 0 ≤ (n:ℝ) by positivity) (Metric.sphere (0:F) R)
  have H := (measure_mono (Metric.ball_subset_closedBall.trans
    (closedBall_subset_projection_sphere e e1 R0)) : (μH[n] : Measure H[e]) (Metric.ball 0 R) ≤ _).trans L
  by_contra! h
  rw [le_antisymm h (zero_le _),mul_zero] at H
  exact P.not_ge H

theorem sphere_surface_mass_positive_finite (e : F) (e1 : ‖e‖ = 1) (c : F) {R : ℝ}
    (R0 : 0 < R) :
    0 < (μH[n] : Measure F) (Metric.sphere c R) ∧
      (μH[n] : Measure F) (Metric.sphere c R) < ⊤ := by
  let T : F ≃ᵢ F := IsometryEquiv.constVAdd c
  have img : T '' Metric.sphere (0:F) R = Metric.sphere c R := by
    have Tc : T 0 = c := by simp [T]
    have H (x : F) : dist (T x) c = dist x 0 := by
      rw [← Tc]
      exact T.isometry.dist_eq x 0
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change dist (T y) c = R
      rw [H]
      exact hy
    · intro hx
      obtain ⟨y,rfl⟩ := T.surjective x
      refine ⟨y, ?_,rfl⟩
      change dist y 0 = R
      rw [← H]
      exact hx
  rw [← img,T.hausdorffMeasure_image]
  exact ⟨centered_sphere_surface_mass_pos e e1 R0,centered_sphere_surface_mass_lt_top R0⟩

#print axioms sphere_cap_surface_mass_lt_top
#print axioms centered_sphere_surface_mass_lt_top
#print axioms centered_sphere_surface_mass_pos
#print axioms sphere_surface_mass_positive_finite
end
end WassersteinHarmonicMapUniqueness
