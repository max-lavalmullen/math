import MathProofs.WassersteinBallDirichletSolution
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

open MeasureTheory Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 500000
variable {d : ℕ}
local notation "E" => SourceEuclidean d

theorem centeredOrthogonal_dist_center (c : E) (A : E ≃ₗᵢ[ℝ] E) (x : E) :
    dist (centeredOrthogonal c A x) c = dist x c := by
  simpa only [centeredOrthogonal_self] using (centeredOrthogonal_isometry c A).dist_eq x c

def centeredOrthogonalBoundary (c : E) {R : ℝ} (R0 : 0 < R) (A : E ≃ₗᵢ[ℝ] E) :
    C(frontier (Metric.ball c R), frontier (Metric.ball c R)) := by
  let T := centeredOrthogonal c A
  have h (p : frontier (Metric.ball c R)) : T p ∈ frontier (Metric.ball c R) := by
    apply (frontier_ball c R0.ne').ge
    change dist (centeredOrthogonal c A (p:E)) c = R
    rw [centeredOrthogonal_dist_center]
    exact Metric.frontier_ball_subset_sphere p.property
  exact ⟨fun p ↦ ⟨T p,h p⟩, ((centeredOrthogonal_isometry c A).continuous.comp
    continuous_subtype_val).subtype_mk h⟩

/-- Covariance of the actual ball harmonic measures under all centered orthogonal maps. -/
theorem ball_harmonic_measure_orthogonal_covariance (c : E) {R : ℝ} (R0 : 0 < R) (hd : 0 < d)
    (μ : Metric.ball c R → ProbabilityMeasure (frontier (Metric.ball c R)))
    (μc : Continuous μ)
    (rep : ∀ (x : Metric.ball c R) (f : C(frontier (Metric.ball c R),ℝ)) (v : E → ℝ),
      SmoothDirichletTrace (Metric.ball c R) f v →
        (∫ z, f z ∂(μ x : Measure (frontier (Metric.ball c R)))) = v x)
    (A : E ≃ₗᵢ[ℝ] E) (x : Metric.ball c R) :
    Measure.map (centeredOrthogonalBoundary c R0 A) (μ x : Measure (frontier (Metric.ball c R))) =
      (μ ⟨centeredOrthogonal c A x, by
        rw [Metric.mem_ball,centeredOrthogonal_dist_center]; exact x.property⟩ :
        Measure (frontier (Metric.ball c R))) := by
  let Ω := Metric.ball c R
  let B := frontier Ω
  let x' : Ω := ⟨centeredOrthogonal c A x, by
    rw [Metric.mem_ball,centeredOrthogonal_dist_center]; exact x.property⟩
  let S := centeredOrthogonalBoundary c R0 A
  let T := centeredOrthogonal c A
  have Sm : Measurable S := S.continuous.measurable
  letI : IsFiniteMeasure (Measure.map S (μ x : Measure B)) := Measure.isFiniteMeasure_map _ _
  change Measure.map S (μ x : Measure B) = (μ x' : Measure B)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map Sm.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  let g := f.compContinuous S
  obtain ⟨u,uc,ur,ui,ub⟩ := ball_harmonic_dirichlet_solution c R0 hd μ μc rep f
  obtain ⟨v,vc,vr,vi,vb⟩ := ball_harmonic_dirichlet_solution c R0 hd μ μc rep g
  have K : IsCompact (closure Ω) := by
    simpa only [Ω,closure_ball c R0.ne'] using isCompact_closedBall c R
  have B0 : B.Nonempty := by
    have ene : ((μ x : Measure B) univ) ≠ 0 := by simp
    obtain ⟨p,_⟩ := nonempty_of_measure_ne_zero ene
    exact ⟨p,p.property⟩
  have Tc : Continuous T := (centeredOrthogonal_isometry c A).continuous
  have TK : MapsTo T (closure Ω) (Metric.closedBall c R) := by
    rw [show closure Ω = Metric.closedBall c R from closure_ball c R0.ne']
    intro z hz
    rw [Metric.mem_closedBall,centeredOrthogonal_dist_center]
    exact hz
  have H : EqOn (u ∘ T) v (closure Ω) := by
    apply radial_boundary_uniqueness Metric.isOpen_ball ((convex_ball c R).isPreconnected) K B0
      (uc.comp Tc.continuousOn TK) (by simpa only [Ω,closure_ball c R0.ne'] using vc)
      (ur.centeredOrthogonal_ball A) vr
    intro z hz
    let p : B := ⟨z,hz⟩
    change u (S p : B) = v p
    rw [ub (S p),vb p]
    rfl
  change (∫ z, g z ∂(μ x : Measure B)) = ∫ z, f z ∂(μ x' : Measure B)
  rw [← vi x, ← ui x']
  exact (H (subset_closure x.property)).symm

#print axioms ball_harmonic_measure_orthogonal_covariance
end
end WassersteinHarmonicMapUniqueness
