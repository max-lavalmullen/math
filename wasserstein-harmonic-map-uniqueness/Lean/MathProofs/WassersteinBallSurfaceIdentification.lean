import MathProofs.WassersteinBallHarmonicCovariance
import MathProofs.CompactHomogeneousProbability
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Hausdorff

open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 550000
variable {d : ℕ}
local notation "E" => SourceEuclidean d

theorem centeredOrthogonalBoundary_isometry (c : E) {R : ℝ} (R0 : 0 < R)
    (A : E ≃ₗᵢ[ℝ] E) : Isometry (centeredOrthogonalBoundary c R0 A) :=
  Isometry.of_dist_eq fun p q ↦ (centeredOrthogonal_isometry c A).dist_eq p q

theorem centeredOrthogonalBoundary_surjective (c : E) {R : ℝ} (R0 : 0 < R)
    (A : E ≃ₗᵢ[ℝ] E) : Function.Surjective (centeredOrthogonalBoundary c R0 A) := by
  intro p
  refine ⟨centeredOrthogonalBoundary c R0 A.symm p, Subtype.ext ?_⟩
  change centeredOrthogonal c A (centeredOrthogonal c A.symm p) = (p:E)
  simp [centeredOrthogonal]

theorem centeredOrthogonalBoundary_transitive (c : E) {R : ℝ} (R0 : 0 < R)
    (p q : frontier (Metric.ball c R)) :
    ∃ A, centeredOrthogonalBoundary c R0 A p = q := by
  have P : ‖(p:E)-c‖ = R := by
    simpa only [Metric.mem_sphere,dist_eq_norm] using Metric.frontier_ball_subset_sphere p.property
  have Q : ‖(q:E)-c‖ = R := by
    simpa only [Metric.mem_sphere,dist_eq_norm] using Metric.frontier_ball_subset_sphere q.property
  let A := (ℝ ∙ (((p:E)-c)-((q:E)-c)))ᗮ.reflection
  refine ⟨A,Subtype.ext ?_⟩
  change c + A ((p:E)-c) = (q:E)
  rw [show A ((p:E)-c) = (q:E)-c from Submodule.reflection_sub (P.trans Q.symm)]
  abel

theorem centered_harmonic_measure_is_normalized_hausdorff (c : E) {R : ℝ} (R0 : 0 < R)
    (hd : 0 < d)
    (μ : Metric.ball c R → ProbabilityMeasure (frontier (Metric.ball c R)))
    (μc : Continuous μ)
    (rep : ∀ (x : Metric.ball c R) (f : C(frontier (Metric.ball c R),ℝ)) (v : E → ℝ),
      SmoothDirichletTrace (Metric.ball c R) f v →
        (∫ z, f z ∂(μ x : Measure (frontier (Metric.ball c R)))) = v x)
    {s : ℝ} (s0 : 0 ≤ s)
    (hn : (μH[s] : Measure (frontier (Metric.ball c R))) univ ≠ 0)
    (ht : (μH[s] : Measure (frontier (Metric.ball c R))) univ ≠ ⊤) :
    (μ ⟨c,Metric.mem_ball_self R0⟩ : Measure (frontier (Metric.ball c R))) =
      ((μH[s] : Measure (frontier (Metric.ball c R))) univ)⁻¹ • μH[s] := by
  let B := frontier (Metric.ball c R)
  let x : Metric.ball c R := ⟨c,Metric.mem_ball_self R0⟩
  let σ : Measure B := μH[s]
  let ν : Measure B := (σ univ)⁻¹ • σ
  letI : IsProbabilityMeasure ν := ⟨by
    change (σ univ)⁻¹ * σ univ = 1
    exact ENNReal.inv_mul_cancel hn ht⟩
  have K : IsCompact B := (isCompact_closedBall c R).of_isClosed_subset
    isClosed_frontier (Metric.frontier_ball_subset_sphere.trans Metric.sphere_subset_closedBall)
  letI : CompactSpace B := isCompact_iff_compactSpace.mp K
  apply compact_homogeneous_probability_unique (μ x : Measure B) ν
  intro p q
  obtain ⟨A,hA⟩ := centeredOrthogonalBoundary_transitive c R0 p q
  let T := centeredOrthogonalBoundary c R0 A
  have iso := centeredOrthogonalBoundary_isometry c R0 A
  refine ⟨T,iso,hA,⟨T.continuous.measurable,?_⟩,⟨T.continuous.measurable,?_⟩⟩
  · have eq := ball_harmonic_measure_orthogonal_covariance c R0 hd μ μc rep A x
    have hx : (⟨centeredOrthogonal c A x, by
        rw [Metric.mem_ball,centeredOrthogonal_dist_center]; exact x.property⟩ :
        Metric.ball c R) = x := Subtype.ext (centeredOrthogonal_self c A)
    rw [hx] at eq
    exact eq
  · change Measure.map T ((σ univ)⁻¹ • σ) = (σ univ)⁻¹ • σ
    rw [Measure.map_smul, iso.map_hausdorffMeasure (Or.inl s0),
      (centeredOrthogonalBoundary_surjective c R0 A).range_eq,Measure.restrict_univ]

#print axioms centeredOrthogonalBoundary_isometry
#print axioms centeredOrthogonalBoundary_surjective
#print axioms centeredOrthogonalBoundary_transitive
#print axioms centered_harmonic_measure_is_normalized_hausdorff
end
end WassersteinHarmonicMapUniqueness
