import MathProofs.WassersteinBoundaryMaximum
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Smooth compactly supported ambient functions generate a dense
algebra on any compact source boundary. -/
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d

theorem compact_set_ambient_cutoff {K : Set E} (hK : IsCompact K) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hK.isBounded
  obtain ⟨χ,hs,hc,_,h1,_⟩ := smooth_cutoff_for_closed_subset_bounded_open
    Metric.isOpen_ball Metric.isBounded_ball hK.isClosed
    (hR.trans (Metric.closedBall_subset_ball (by linarith : R < R + 1)))
  exact ⟨χ,hs,hc,h1⟩

def smoothTraceAlgebra (K : Set E) (hK : IsCompact K) : Subalgebra ℝ C(K,ℝ) where
  carrier := {r | ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    ∀ x : K, r x = f x}
  zero_mem' := ⟨0,contDiff_const,HasCompactSupport.zero,fun _ ↦ rfl⟩
  add_mem' := by
    rintro r s ⟨f,fs,fc,fe⟩ ⟨g,gs,gc,ge⟩
    exact ⟨f+g,fs.add gs,fc.add gc,fun x ↦ by change r x + s x = f x + g x; rw [fe,ge]⟩
  one_mem' := by
    obtain ⟨χ,hs,hc,h1⟩ := compact_set_ambient_cutoff hK
    exact ⟨χ,hs,hc,fun x ↦ (h1 x x.property).symm⟩
  mul_mem' := by
    rintro r s ⟨f,fs,fc,fe⟩ ⟨g,gs,_,ge⟩
    exact ⟨f*g,fs.mul gs,fc.mul_right,fun x ↦ by change r x * s x = f x * g x; rw [fe,ge]⟩
  algebraMap_mem' := by
    intro t
    obtain ⟨χ,hs,hc,h1⟩ := compact_set_ambient_cutoff hK
    exact ⟨fun x ↦ t * χ x,contDiff_const.mul hs,hc.mul_left,fun x ↦ by
      change t = t * χ x
      rw [h1 x x.property, mul_one]⟩

theorem smooth_trace_algebra_separates {K : Set E} (hK : IsCompact K) :
    (smoothTraceAlgebra K hK).SeparatesPoints := by
  intro x y hxy
  have diff : (x : E) ≠ (y : E) := fun h ↦ hxy (Subtype.ext h)
  obtain ⟨i,hi⟩ : ∃ i : Fin d, (x : E) i ≠ (y : E) i := by
    by_contra! h
    apply diff
    ext k
    exact h k
  obtain ⟨χ,χs,χc,χ1⟩ := compact_set_ambient_cutoff hK
  let P : E →L[ℝ] ℝ := EuclideanSpace.proj i
  let g : E → ℝ := fun z ↦ χ z * P z
  have gs : ContDiff ℝ ∞ g := χs.mul P.contDiff
  let f : C(K,ℝ) := ⟨fun z ↦ g z, gs.continuous.comp continuous_subtype_val⟩
  refine ⟨(f : K → ℝ),⟨f,⟨g,gs,χc.mul_right,fun _ ↦ rfl⟩, rfl⟩,?_⟩
  change g x ≠ g y
  simpa [g,P,χ1 _ x.property,χ1 _ y.property] using hi

theorem smooth_trace_algebra_dense {K : Set E} (hK : IsCompact K) :
    Dense ((smoothTraceAlgebra K hK) : Set C(K,ℝ)) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have H := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (smoothTraceAlgebra K hK) (smooth_trace_algebra_separates hK)
  exact dense_iff_closure_eq.mpr (congrArg (fun S : Subalgebra ℝ C(K,ℝ) ↦ (S : Set C(K,ℝ))) H)

#print axioms compact_set_ambient_cutoff
#print axioms smooth_trace_algebra_separates
#print axioms smooth_trace_algebra_dense
end
end WassersteinHarmonicMapUniqueness
