import MathProofs.WassersteinCanonicalPoissonRep
import MathProofs.WassersteinHarmonicKernelNullSets

/-! The variationally constructed harmonic kernel is unique on
continuous smooth-boundary tests, and its null sets are independent of
the interior pole on a connected source. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

theorem canonical_weak_lift_fibers_unique {Ω : Set E} (oΩ : IsOpen Ω)
    {R : ℝ} (r0 : 0 ≤ R) (sub : Ω ⊆ Metric.closedBall 0 R)
    (κ η : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] [IsMarkovKernel η]
    (rκ : CanonicalWeakLiftKernel κ) (rη : CanonicalWeakLiftKernel η) :
    ∀ x, κ x = η x := by
  intro x
  let p : ProbabilityMeasure (frontier Ω) := ⟨κ x,inferInstance⟩
  let q : ProbabilityMeasure (frontier Ω) := ⟨η x,inferInstance⟩
  have eq := source_boundary_harmonic_probability_unique oΩ r0 sub (Nat.succ_pos d) x p q
    (rκ x) (rη x)
  exact congrArg (fun u : ProbabilityMeasure (frontier Ω) ↦ (u : Measure (frontier Ω))) eq

theorem ambient_canonical_harmonic_pole_ac {Ω : Set E} (oΩ : IsOpen Ω)
    (con : IsPreconnected Ω) {R : ℝ} (r0 : 0 ≤ R) (sub : Ω ⊆ Metric.closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (x y : Ω) : ambientHarmonicFiber κ x ≪ ambientHarmonicFiber κ y := by
  intro A hA
  obtain ⟨B,AB,mB,zB⟩ := exists_measurable_superset_of_null hA
  apply measure_mono_null AB
  have h := source_boundary_harmonic_same_null_sets oΩ con r0 sub (Nat.succ_pos d) κ rep y x
  unfold ambientHarmonicFiber at zB ⊢
  rw [Measure.map_apply measurable_subtype_coe mB] at zB ⊢
  exact h zB

theorem canonical_surface_absoluteContinuity_one_pole {Ω : Set E} (oΩ : IsOpen Ω)
    (con : IsPreconnected Ω) {R : ℝ} (r0 : 0 ≤ R) (sub : Ω ⊆ Metric.closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (p : Ω) :
    ((∀ x, ambientHarmonicFiber κ x ≪ sourceSurface Ω) ↔
      ambientHarmonicFiber κ p ≪ sourceSurface Ω) ∧
    ((∀ x, sourceSurface Ω ≪ ambientHarmonicFiber κ x) ↔
      sourceSurface Ω ≪ ambientHarmonicFiber κ p) := by
  refine ⟨⟨fun h ↦ h p,fun h x ↦ ?_⟩,⟨fun h ↦ h p,fun h x ↦ ?_⟩⟩
  · exact (ambient_canonical_harmonic_pole_ac oΩ con r0 sub κ rep x p).trans h
  · exact h.trans (ambient_canonical_harmonic_pole_ac oΩ con r0 sub κ rep p x)

#print axioms canonical_weak_lift_fibers_unique
#print axioms ambient_canonical_harmonic_pole_ac
#print axioms canonical_surface_absoluteContinuity_one_pole
end
end WassersteinHarmonicMapUniqueness
