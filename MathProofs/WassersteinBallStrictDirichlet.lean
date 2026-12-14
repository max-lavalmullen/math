import MathProofs.WassersteinBallDirichletSolution

open MeasureTheory Set
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 350000
variable {d : ℕ}
local notation "E" => SourceEuclidean d

theorem ball_nonzero_nonneg_boundary_integral_pos (a : E) {r : ℝ} (r0 : 0 < r) (hd : 0 < d)
    (μ : Metric.ball a r → ProbabilityMeasure (frontier (Metric.ball a r)))
    (μc : Continuous μ)
    (rep : ∀ (x : Metric.ball a r) (f : C(frontier (Metric.ball a r),ℝ)) (v : E → ℝ),
      SmoothDirichletTrace (Metric.ball a r) f v →
        (∫ z, f z ∂(μ x : Measure (frontier (Metric.ball a r)))) = v x)
    (f : BoundedContinuousFunction (frontier (Metric.ball a r)) ℝ)
    (f0 : ∀ b, 0 ≤ f b) {p : frontier (Metric.ball a r)} (fp : 0 < f p)
    (x : Metric.ball a r) :
    0 < ∫ z, f z ∂(μ x : Measure (frontier (Metric.ball a r))) := by
  let Ω := Metric.ball a r
  obtain ⟨u,uc,uh,ui,ub⟩ := ball_harmonic_dirichlet_solution a r0 hd μ μc rep f
  have u0 (z : E) (hz : z ∈ Ω) : 0 ≤ u z :=
    (ui (⟨z,hz⟩ : Ω)).symm ▸ integral_nonneg f0
  rw [← ui x]
  by_contra! h
  have z := radial_strong_minimum Metric.isOpen_ball (convex_ball a r).isPreconnected
    (uc.mono Metric.ball_subset_closedBall) uh u0 x.property (le_antisymm h (u0 x x.property))
  have cl : EqOn u (fun _ ↦ (0:ℝ)) (Metric.closedBall a r) :=
    (show EqOn u (fun _ ↦ (0:ℝ)) Ω from fun _ hy ↦ z _ hy).of_subset_closure
      uc continuousOn_const Metric.ball_subset_closedBall (closure_ball a r0.ne').ge
  have p0 := cl (Metric.sphere_subset_closedBall (Metric.frontier_ball_subset_sphere p.property))
  rw [ub p] at p0
  exact fp.ne' p0

#print axioms ball_nonzero_nonneg_boundary_integral_pos
end
end WassersteinHarmonicMapUniqueness
