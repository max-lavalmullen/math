import MathProofs.WassersteinBallStrictDirichlet
import MathProofs.WassersteinBallSurfaceVerified

open MeasureTheory Set
open scoped Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 420000
variable {d : ℕ}
local notation "E" => SourceEuclidean d

theorem ball_disjoint_smooth_bumps_positive_harmonic_lifts (a : E) {r : ℝ}
    (r0 : 0 < r) (hd : 0 < d) (p q : frontier (Metric.ball a r)) (pq : p ≠ q) :
    let Ω := Metric.ball a r
    ∃ (f g u v : E → ℝ), ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
      HasCompactSupport f ∧ HasCompactSupport g ∧ f p = 1 ∧ g q = 1 ∧
      (∀ z, f z ∈ Icc (0:ℝ) 1 ∧ g z ∈ Icc (0:ℝ) 1 ∧ f z * g z = 0) ∧
      ContinuousOn u (Metric.closedBall a r) ∧ ContinuousOn v (Metric.closedBall a r) ∧
      HasInteriorRadialMean Ω u ∧ HasInteriorRadialMean Ω v ∧
      (∀ z ∈ Ω, u z ∈ Ioc (0:ℝ) 1 ∧ v z ∈ Ioc (0:ℝ) 1) ∧
      EqOn u f (frontier Ω) ∧ EqOn v g (frontier Ω) := by
  let Ω := Metric.ball a r
  let B := frontier Ω
  let D := dist (p:E) (q:E)
  have D0 : 0 < D := dist_pos.mpr (fun e ↦ pq (Subtype.ext e))
  let f : ContDiffBump (p:E) := ⟨D/8,D/4,by positivity,by linarith⟩
  let g : ContDiffBump (q:E) := ⟨D/8,D/4,by positivity,by linarith⟩
  have fp : f p = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [f]; positivity))
  have gq : g q = 1 := g.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [g]; positivity))
  have dis (z : E) : f z * g z = 0 := by
    by_contra! H
    have F : z ∈ Function.support (⇑f) := fun h ↦ H (by simp [h])
    have G : z ∈ Function.support (⇑g) := fun h ↦ H (by simp [h])
    rw [f.support_eq] at F
    rw [g.support_eq] at G
    have F' : dist z (p:E) < D/4 := F
    have G' : dist z (q:E) < D/4 := G
    have T := dist_triangle (p:E) z (q:E)
    rw [dist_comm (p:E) z] at T
    change D ≤ _ at T
    linarith
  obtain ⟨μ,μc,rep,_,_⟩ := ball_harmonic_measure_exists_with_surface_law a r0 hd
  have K : IsCompact B := (isCompact_closedBall a r).of_isClosed_subset isClosed_frontier
    (Metric.frontier_ball_subset_sphere.trans Metric.sphere_subset_closedBall)
  letI : CompactSpace B := isCompact_iff_compactSpace.mp K
  let F : BoundedContinuousFunction B ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun z ↦ f z,f.continuous.comp continuous_subtype_val⟩
  let G : BoundedContinuousFunction B ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun z ↦ g z,g.continuous.comp continuous_subtype_val⟩
  obtain ⟨u,uc,um,ui,ub⟩ := ball_harmonic_dirichlet_solution a r0 hd μ μc rep F
  obtain ⟨v,vc,vm,vi,vb⟩ := ball_harmonic_dirichlet_solution a r0 hd μ μc rep G
  have posF (x : Ω) := ball_nonzero_nonneg_boundary_integral_pos a r0 hd μ μc rep F
    (fun z ↦ f.nonneg' z) (show 0 < F p by change 0 < f p; rw [fp]; exact zero_lt_one) x
  have posG (x : Ω) := ball_nonzero_nonneg_boundary_integral_pos a r0 hd μ μc rep G
    (fun z ↦ g.nonneg' z) (show 0 < G q by change 0 < g q; rw [gq]; exact zero_lt_one) x
  have integr (h : BoundedContinuousFunction B ℝ) (x : Ω) :
      Integrable (⇑h) (μ x : Measure B) :=
    Integrable.of_bound h.continuous.aestronglyMeasurable ‖h‖ (ae_of_all _ h.norm_coe_le_norm)
  have le1 (h : BoundedContinuousFunction B ℝ) (h1 : ∀ z, h z ≤ 1) (x : Ω) :
      (∫ z, h z ∂(μ x : Measure B)) ≤ 1 := by
    calc
      _ ≤ ∫ _ : B, (1:ℝ) ∂(μ x : Measure B) :=
        integral_mono (integr h x) (integrable_const _) h1
      _ = _ := by
        rw [integral_const,measureReal_def]
        have V : ((μ x : Measure B) univ) = 1 := (μ x).property.measure_univ
        change ((μ x : Measure B) univ).toReal • (1:ℝ) = 1
        rw [V]
        norm_num
  refine ⟨f,g,u,v,f.contDiff,g.contDiff,f.hasCompactSupport,g.hasCompactSupport,fp,gq,
    fun z ↦ ⟨⟨f.nonneg,f.le_one⟩,⟨g.nonneg,g.le_one⟩,dis z⟩,
    uc,vc,um,vm,?_,fun z hz ↦ ub ⟨z,hz⟩,fun z hz ↦ vb ⟨z,hz⟩⟩
  intro z hz
  let x : Ω := ⟨z,hz⟩
  change u x ∈ Ioc (0:ℝ) 1 ∧ v x ∈ Ioc (0:ℝ) 1
  rw [ui x,vi x]
  exact ⟨⟨posF x,le1 F (fun _ ↦ f.le_one) x⟩,⟨posG x,le1 G (fun _ ↦ g.le_one) x⟩⟩

#print axioms ball_disjoint_smooth_bumps_positive_harmonic_lifts
end
end WassersteinHarmonicMapUniqueness
