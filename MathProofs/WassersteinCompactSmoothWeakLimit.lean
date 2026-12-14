import MathProofs.WassersteinCountableSmoothObservables
import MathProofs.WassersteinConfinedMetric

/-! Convergence of smooth tests becomes weak convergence on the common
compact state space, hence convergence in the confined transport metric. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory Function
open scoped ENNReal Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1600000
variable {q : ℕ}
local notation "Y" => Coord q

def compactLiftLaw {K : Set Y} (cK : IsCompact K) (μ : Measure Y)
    [IsProbabilityMeasure μ] (sup : μ Kᶜ = 0) : ProbabilityMeasure K :=
  ⟨μ.comap Subtype.val, (MeasurableEmbedding.subtype_coe cK.measurableSet).isProbabilityMeasure_comap
    (by rwa [Subtype.range_coe])⟩

theorem confined_compact_lift_law {K : Set Y} (cK : IsCompact K) (μ : Measure Y)
    [IsProbabilityMeasure μ] (sup : μ Kᶜ = 0) :
    confinedLaw (compactLiftLaw cK μ sup) = μ := by
  change (μ.comap (Subtype.val : K → Y)).map Subtype.val = μ
  rw [map_comap_subtype_coe cK.measurableSet,restrict_eq_self_of_ae_mem (ae_iff.mpr sup)]

theorem compact_smooth_moments_imply_weak_limit {K : Set Y} (cK : IsCompact K)
    {ι : Type*} {F : Filter ι}
    (ν : ι → ProbabilityMeasure K) (μ : ProbabilityMeasure K)
    (h : ∀ f : Y → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Tendsto (fun i ↦ ∫ z, f z ∂confinedLaw (ν i)) F (𝓝 (∫ z, f z ∂confinedLaw μ))) :
    Tendsto ν F (𝓝 μ) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp cK
  have em : MeasurableEmbedding (Subtype.val : K → Y) := MeasurableEmbedding.subtype_coe cK.measurableSet
  have L (f : C(K,ℝ)) (hf : f ∈ (targetSmoothAlgebra K cK : Set C(K,ℝ))) :
      Tendsto (fun i ↦ ∫ z, f z ∂(ν i : Measure K)) F (𝓝 (∫ z, f z ∂(μ : Measure K))) := by
    obtain ⟨g,gs,gc,e⟩ := hf
    simp_rw [e,← em.integral_map]
    exact h g gs gc
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let g : C(K,ℝ) := f.toContinuousMap
  change Tendsto (fun i ↦ ∫ z, g z ∂(ν i : Measure K)) F (𝓝 (∫ z, g z ∂(μ : Measure K)))
  apply Metric.tendsto_nhds.mpr
  intro ε eε
  obtain ⟨f,fs,fg⟩ := Metric.mem_closure_iff.mp (target_smooth_algebra_dense cK g) (ε/3) (by positivity)
  have near := Metric.tendsto_nhds.mp (L f fs) (ε/3) (by positivity)
  filter_upwards [near] with i hi
  have d : ‖g-f‖ < ε/3 := by
    simpa only [dist_eq_norm] using fg
  have e₁ := probability_integral_dist_le_norm (ν i) g f
  have e₂ := probability_integral_dist_le_norm μ g f
  have T1 := dist_triangle (∫ z, g z ∂(ν i : Measure K))
    (∫ z, f z ∂(ν i : Measure K)) (∫ z, g z ∂(μ : Measure K))
  have T2 := dist_triangle (∫ z, f z ∂(ν i : Measure K))
    (∫ z, f z ∂(μ : Measure K)) (∫ z, g z ∂(μ : Measure K))
  rw [dist_comm (∫ z, f z ∂(μ : Measure K)) (∫ z, g z ∂(μ : Measure K))] at T2
  linarith only [e₁,e₂,T1,T2,hi,d]

#print axioms confined_compact_lift_law
#print axioms compact_smooth_moments_imply_weak_limit
end
end WassersteinHarmonicMapUniqueness
