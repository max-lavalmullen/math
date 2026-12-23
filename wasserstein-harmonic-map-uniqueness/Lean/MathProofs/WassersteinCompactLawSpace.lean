import MathProofs.WassersteinCompactProbabilityEndpoint

/-! Weak probability compactness is independent of source harmonic
kernels and of measurable moment inversion. -/
open MeasureTheory Set Filter Topology
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1350000
variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

theorem compactSpace_weak_probability : CompactSpace (ProbabilityMeasure K) := by
  apply isCompact_univ_iff.mp
  apply isCompact_iff_ultrafilter_le_nhds'.mpr
  intro F _
  letI : NeBot (F : Filter (ProbabilityMeasure K)) := inferInstance
  have lim (f : C(K,ℝ)) (hf : f ∈ (univ : Set C(K,ℝ))) :
      ∃ a, Tendsto (fun i : ProbabilityMeasure K ↦ ∫ z,f z ∂(i : Measure K)) (↑F) (𝓝 a) := by
    let M (i : ProbabilityMeasure K) := ∫ z,f z ∂(i : Measure K)
    have bd (i : ProbabilityMeasure K) : M i ∈ Icc (-‖f‖) ‖f‖ := by
      have h := probability_integral_dist_le_norm i f 0
      have e : (∫ z,(0 : C(K,ℝ)) z ∂(i : Measure K)) = 0 := by simp
      rw [e,Real.dist_eq,sub_zero,sub_zero] at h
      exact abs_le.mp h
    have mem : Icc (-‖f‖) ‖f‖ ∈ F.map M := by
      change M ⁻¹' Icc (-‖f‖) ‖f‖ ∈ (F : Filter (ProbabilityMeasure K))
      exact Eventually.of_forall bd
    obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds' (F.map M) mem
    exact ⟨a,ha⟩
  obtain ⟨a,ha⟩ := compact_probability_weak_endpoint_of_dense_moments id dense_univ lim
  exact ⟨a,mem_univ a,by simpa only [tendsto_id',Filter.map_id] using ha⟩

#print axioms compactSpace_weak_probability
end
end WassersteinHarmonicMapUniqueness
