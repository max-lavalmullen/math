import MathProofs.WassersteinMetricTraceUniqueness
import MathProofs.WassersteinPublishedDiskFullExample

/-! Reader-facing statement in the manuscript's original source
coordinates, without a chosen radius or auxiliary harmonic estimate. -/
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "T" => phaseCoordinatesToEuclidean (d+1)

theorem published_positive_ac_boundary_uniqueness
    {Ω : Set E} (oΩ : IsOpen Ω) (con : IsConnected Ω) (bΩ : Bornology.IsBounded Ω)
    (ch : HasRigidLipschitzBoundaryCharts Ω)
    {K : Set Y} (hq : 0 < q) (hK : IsCompact K) (iK : (interior K).Nonempty) (cK : Convex ℝ K)
    {g : E → ProbabilityMeasure K} (mg : Measurable g)
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    (trκ : BilipAETraceClass Ω K (fun x ↦ ambientProbabilityLaw (g x)) κ)
    (trη : BilipAETraceClass Ω K (fun x ↦ ambientProbabilityLaw (g x)) η)
    (finite : dirichletEnergy ((T) ⁻¹' Ω) κ < ⊤)
    (mκ : ∀ (σ : Kernel X Y) [IsMarkovKernel σ],
      BilipAETraceClass Ω K (fun x ↦ ambientProbabilityLaw (g x)) σ →
      dirichletEnergy ((T) ⁻¹' Ω) κ ≤ dirichletEnergy ((T) ⁻¹' Ω) σ)
    (mη : ∀ (σ : Kernel X Y) [IsMarkovKernel σ],
      BilipAETraceClass Ω K (fun x ↦ ambientProbabilityLaw (g x)) σ →
      dirichletEnergy ((T) ⁻¹' Ω) η ≤ dirichletEnergy ((T) ⁻¹' Ω) σ)
    (positive : sourceSurface Ω {x | confinedLaw (g x) ≪ volume} ≠ 0) :
    κ =ᵐ[(volume : Measure X).restrict ((T) ⁻¹' Ω)] η := by
  have same : euclidSourceDomain ((T) ⁻¹' Ω) = Ω := by
    ext x
    change (T).symm x ∈ (T) ⁻¹' Ω ↔ x ∈ Ω
    simp
  obtain ⟨R,sub⟩ := (Metric.isBounded_iff_subset_ball (0:E)).mp bΩ
  let r := max R 0
  have r0 : 0 ≤ r := le_max_right R 0
  have Sr : Ω ⊆ Metric.closedBall 0 r := fun x hx =>
    (show dist x 0 < R from sub hx).le.trans (le_max_left R 0)
  refine actual_metric_trace_uniqueness (oΩ.preimage (T).continuous)
    (same.symm ▸ con) (same.symm ▸ bΩ) (same.symm ▸ ch) r0 (same.symm ▸ Sr)
    hq hK (iK.mono interior_subset) cK κ η mg (same.symm ▸ trκ) (same.symm ▸ trη) finite
    ?_ ?_ (same.symm ▸ positive)
  · intro σ _ hσ
    exact mκ σ (same ▸ hσ)
  · intro σ _ hσ
    exact mη σ (same ▸ hσ)

#print axioms published_positive_ac_boundary_uniqueness
#print axioms published_smooth_singular_disk_full_example
end
end WassersteinHarmonicMapUniqueness
