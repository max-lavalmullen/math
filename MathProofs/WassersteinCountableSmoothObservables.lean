import MathProofs.WassersteinPhaseSliceIntegrability
import MathProofs.WassersteinDenseFiniteMeasureTests
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! A single countable family of smooth compact ambient observables
separates all finite laws supported on a fixed compact target. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory
open scoped ENNReal ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 850000
variable {q : ℕ}
local notation "E" => Coord q

def targetSmoothAlgebra (K : Set E) (hK : IsCompact K) : Subalgebra ℝ C(K,ℝ) where
  carrier := {r | ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    ∀ x : K, r x = f x}
  zero_mem' := ⟨0,contDiff_const,HasCompactSupport.zero,fun _ ↦ rfl⟩
  add_mem' := by
    rintro r s ⟨f,fs,fc,fe⟩ ⟨g,gs,gc,ge⟩
    exact ⟨f+g,fs.add gs,fc.add gc,fun x ↦ by change r x + s x = f x + g x; rw [fe,ge]⟩
  one_mem' := by
    obtain ⟨χ,hs,hc,h1⟩ := compact_target_cutoff_one hK
    exact ⟨χ,hs,hc,fun x ↦ (h1 x x.property).eq_of_nhds.symm⟩
  mul_mem' := by
    rintro r s ⟨f,fs,fc,fe⟩ ⟨g,gs,_,ge⟩
    exact ⟨f*g,fs.mul gs,fc.mul_right,fun x ↦ by change r x * s x = f x * g x; rw [fe,ge]⟩
  algebraMap_mem' := by
    intro t
    obtain ⟨χ,hs,hc,h1⟩ := compact_target_cutoff_one hK
    exact ⟨fun x ↦ t * χ x,contDiff_const.mul hs,hc.mul_left,fun x ↦ by
      change t = t * χ x
      rw [(h1 x x.property).eq_of_nhds, mul_one]⟩

theorem target_smooth_algebra_separates {K : Set E} (hK : IsCompact K) :
    (targetSmoothAlgebra K hK).SeparatesPoints := by
  intro x y hxy
  have diff : (x : E) ≠ (y : E) := fun h ↦ hxy (Subtype.ext h)
  obtain ⟨i,hi⟩ : ∃ i : Fin q, (x : E) i ≠ (y : E) i := by
    by_contra! h
    apply diff
    ext k
    exact h k
  obtain ⟨χ,χs,χc,χ1⟩ := compact_target_cutoff_one hK
  let g : E → ℝ := fun z ↦ χ z * z i
  have gs : ContDiff ℝ ∞ g := χs.mul (contDiff_apply ℝ ℝ i)
  let f : C(K,ℝ) := ⟨fun z ↦ g z, gs.continuous.comp continuous_subtype_val⟩
  refine ⟨(f : K → ℝ),⟨f,⟨g,gs,χc.mul_right,fun _ ↦ rfl⟩, rfl⟩,?_⟩
  change g x ≠ g y
  simpa only [g,(χ1 x x.property).eq_of_nhds,(χ1 y y.property).eq_of_nhds,one_mul] using hi

theorem target_smooth_algebra_dense {K : Set E} (hK : IsCompact K) :
    Dense ((targetSmoothAlgebra K hK) : Set C(K,ℝ)) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have H := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (targetSmoothAlgebra K hK) (target_smooth_algebra_separates hK)
  exact dense_iff_closure_eq.mpr (congrArg (fun S : Subalgebra ℝ C(K,ℝ) ↦ (S : Set C(K,ℝ))) H)

theorem compact_target_has_countable_smooth_separating_tests {K : Set E} (hK : IsCompact K) :
    ∃ D : Set (E → ℝ), D.Countable ∧
      (∀ f ∈ D, ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧
      ∀ (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
        μ Kᶜ = 0 → ν Kᶜ = 0 →
        (∀ f ∈ D, (∫ y, f y ∂μ) = ∫ y, f y ∂ν) → μ = ν := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨D,ds,dc,dd⟩ := (target_smooth_algebra_dense hK).exists_countable_dense_subset
  have H (r : D) : ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ∀ x : K, r.val x = f x := ds r.property
  choose f fs fc fe using H
  let S : Set (E → ℝ) := Set.range f
  letI : Countable D := dc.to_subtype
  refine ⟨S,Set.countable_range f,?_,?_⟩
  · rintro g ⟨r,rfl⟩
    exact ⟨fs r,fc r⟩
  · intro μ ν _ _ cμ cν eq
    let μK := μ.comap (Subtype.val : K → E)
    let νK := ν.comap (Subtype.val : K → E)
    have mμ : μK.map Subtype.val = μ := by
      rw [map_comap_subtype_coe hK.measurableSet,
        Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr cμ)]
    have mν : νK.map Subtype.val = ν := by
      rw [map_comap_subtype_coe hK.measurableSet,
        Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr cν)]
    have em : MeasurableEmbedding (Subtype.val : K → E) :=
      MeasurableEmbedding.subtype_coe hK.measurableSet
    have e : μK = νK := by
      apply finite_measure_eq_of_dense_tests μK νK D dd
      intro r hr
      let z : D := ⟨r,hr⟩
      simp_rw [show ∀ y : K, r y = f z y from fe z]
      change (∫ y : K, f z y ∂μK) =
        ∫ y : K, f z y ∂νK
      rw [← em.integral_map (μ:=μK) (f z),← em.integral_map (μ:=νK) (f z),mμ,mν]
      exact eq _ ⟨z,rfl⟩
    exact mμ.symm.trans ((congrArg (Measure.map Subtype.val) e).trans mν)

#print axioms target_smooth_algebra_dense
#print axioms compact_target_has_countable_smooth_separating_tests
end
end WassersteinHarmonicMapUniqueness
