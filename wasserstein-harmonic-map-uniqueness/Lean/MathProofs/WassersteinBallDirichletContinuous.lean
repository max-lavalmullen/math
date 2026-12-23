import MathProofs.WassersteinBallBoundaryWeakLimit
import Mathlib.Topology.Piecewise
import Mathlib.MeasureTheory.Measure.DiracProba

open MeasureTheory Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 500000
variable {d : ℕ}
local notation "E" => SourceEuclidean d

/-- The closed-ball harmonic kernel is an actual continuous map into probability
measures, including its Dirac values on the boundary. -/
theorem ball_harmonic_measure_closed_extension (c : E) {R : ℝ} (R0 : 0 < R)
    (μ : Metric.ball c R → ProbabilityMeasure (frontier (Metric.ball c R)))
    (μc : Continuous μ)
    (rep : ∀ (x : Metric.ball c R) (f : C(frontier (Metric.ball c R),ℝ)) (v : E → ℝ),
      SmoothDirichletTrace (Metric.ball c R) f v →
        (∫ z, f z ∂(μ x : Measure (frontier (Metric.ball c R)))) = v x) :
    ∃ U : C(Metric.closedBall c R, ProbabilityMeasure (frontier (Metric.ball c R))),
      (∀ x : Metric.ball c R, U ⟨x, Metric.ball_subset_closedBall x.property⟩ = μ x) ∧
      (∀ p : frontier (Metric.ball c R),
        U ⟨p, Metric.sphere_subset_closedBall (Metric.frontier_ball_subset_sphere p.property)⟩ =
          ⟨Measure.dirac p, Measure.dirac.isProbabilityMeasure⟩) := by
  classical
  let Ω := Metric.ball c R
  let K := Metric.closedBall c R
  let X := ProbabilityMeasure (frontier Ω)
  let D (p : frontier Ω) : X := ⟨Measure.dirac p,Measure.dirac.isProbabilityMeasure⟩
  have bound : Ω ⊆ K := Metric.ball_subset_closedBall
  have bd : K ∩ Ωᶜ ⊆ frontier Ω := by
    intro x hx
    rw [frontier, Metric.isOpen_ball.interior_eq, closure_ball c R0.ne']
    exact hx
  have bo : frontier Ω ⊆ Ωᶜ := by
    rw [frontier, Metric.isOpen_ball.interior_eq]
    exact diff_subset_compl _ _
  have Dcont : Continuous D := continuous_diracProba
  let f : E → X := Function.extend (Subtype.val : Ω → E) μ (fun _ ↦ μ ⟨c, Metric.mem_ball_self R0⟩)
  let g : E → X := Function.extend (Subtype.val : frontier Ω → E) D
    (fun _ ↦ μ ⟨c, Metric.mem_ball_self R0⟩)
  have fe (x : Ω) : f x = μ x := Subtype.val_injective.extend_apply _ _ _
  have ge (p : frontier Ω) : g p = D p := Subtype.val_injective.extend_apply _ _ _
  have fc : ContinuousOn f Ω := by
    apply continuousOn_iff_continuous_restrict.mpr
    change Continuous (fun x : Ω ↦ f x)
    simpa only [fe] using μc
  have gc : ContinuousOn g (frontier Ω) := by
    apply continuousOn_iff_continuous_restrict.mpr
    change Continuous (fun x : frontier Ω ↦ g x)
    simpa only [ge] using Dcont
  have C : ContinuousOn (Ω.piecewise f g) K := by
    apply ContinuousOn.piecewise' _ _ (fc.mono inter_subset_right) (gc.mono bd)
    · intro a ha
      let p : frontier Ω := ⟨a,ha.2⟩
      have F : 𝓝[Ω] a = map (Subtype.val : Ω → E) (comap Subtype.val (𝓝 a)) := by
        rw [map_comap, Subtype.range_val, nhdsWithin]
      rw [piecewise_eq_of_notMem _ _ _ (bo ha.2), ge p, inter_eq_right.mpr bound, F, tendsto_map'_iff]
      change Tendsto (fun x : Ω ↦ f x) (comap Subtype.val (𝓝 (p:E))) (𝓝 (D p))
      simp only [fe]
      exact ball_harmonic_measure_boundary_weak_limit c R0 μ rep p id
        (show Tendsto (Subtype.val : Ω → E) (comap Subtype.val (𝓝 (p:E))) (𝓝 (p:E)) from map_comap_le)
    · intro a ha
      rw [piecewise_eq_of_notMem _ _ _ (bo ha.2)]
      exact (gc a ha.2).mono bd
  refine ⟨⟨fun x : K ↦ Ω.piecewise f g x,continuousOn_iff_continuous_restrict.mp C⟩,?_,?_⟩
  · intro x
    change Ω.piecewise f g (x:E) = μ x
    rw [piecewise_eq_of_mem _ _ _ x.property, fe]
  · intro p
    change Ω.piecewise f g (p:E) = D p
    rw [piecewise_eq_of_notMem _ _ _ (bo p.property), ge]

#print axioms ball_harmonic_measure_closed_extension
end
end WassersteinHarmonicMapUniqueness
