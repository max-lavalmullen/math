import MathProofs.WassersteinHighDimReverseHolderReduction
import MathProofs.WassersteinMetricMinimumWeakEquivalence

/-! State the uniqueness reduction directly for finite-energy minimizers
    in the metric endpoint trace class, rather than imposing weak-boundary
    minimality or equality as extra assumptions. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Metric
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "V" => Fin (d+1) → Phase (d+1) q → Y
local notation "T" => phaseCoordinatesToEuclidean (d+1)

set_option maxHeartbeats 2300000 in
theorem actual_metric_trace_uniqueness_of_highdim_reverse_holder {Ω : Set X} (oΩ : IsOpen Ω)
    (con : IsConnected (euclidSourceDomain Ω))
    (bΩ : Bornology.IsBounded (euclidSourceDomain Ω))
    (ch : HasRigidLipschitzBoundaryCharts (euclidSourceDomain Ω))
    {R : ℝ} (r0 : 0 ≤ R) (sub : euclidSourceDomain Ω ⊆ Metric.closedBall 0 R)
    {K : Set Y} (hq : 0 < q) (hK : IsCompact K) (neK : K.Nonempty) (cK : Convex ℝ K)
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    {g : E → ProbabilityMeasure K} (mg : Measurable g)
    (trκ : BilipAETraceClass (euclidSourceDomain Ω) K (fun x ↦ ambientProbabilityLaw (g x)) κ)
    (trη : BilipAETraceClass (euclidSourceDomain Ω) K (fun x ↦ ambientProbabilityLaw (g x)) η)
    (finite : dirichletEnergy Ω κ < ⊤)
    (minκ : ∀ (σ : Kernel X Y) [IsMarkovKernel σ],
      BilipAETraceClass (euclidSourceDomain Ω) K (fun x ↦ ambientProbabilityLaw (g x)) σ →
      dirichletEnergy Ω κ ≤ dirichletEnergy Ω σ)
    (minη : ∀ (σ : Kernel X Y) [IsMarkovKernel σ],
      BilipAETraceClass (euclidSourceDomain Ω) K (fun x ↦ ambientProbabilityLaw (g x)) σ →
      dirichletEnergy Ω η ≤ dirichletEnergy Ω σ)
    (pos : sourceSurface (euclidSourceDomain Ω) {x | confinedLaw (g x) ≪ volume} ≠ 0)
    (rh : 2 ≤ d+1 → ∀ (Kω : Kernel (euclidSourceDomain Ω) (frontier (euclidSourceDomain Ω)))
      [IsMarkovKernel Kω], CanonicalWeakLiftKernel Kω →
      ∀ p : euclidSourceDomain Ω,
        FixedPoleSurfaceL2ReverseHolder (Ω:=euclidSourceDomain Ω) (ambientHarmonicFiber Kω p)) :
    κ =ᵐ[(volume : Measure X).restrict Ω] η := by
  let D := euclidSourceDomain Ω
  have Dpre : T ⁻¹' D = Ω := by
    ext x
    change ((T).symm (T x) ∈ Ω) ↔ x ∈ Ω
    rw [(T).symm_apply_apply]
  have oD := euclidSourceDomain_open oΩ
  have nD : Dᶜ.Nonempty := by
    by_contra h
    have H : D = univ := by
      simpa only [compl_compl,compl_empty] using congrArg compl (not_nonempty_iff_eq_empty.mp h)
    exact (NormedSpace.unbounded_univ ℝ E) (H ▸ bΩ)
  obtain ⟨v,hv⟩ := admissibleVelocity_exists_of_energy_lt_top finite
  obtain ⟨w,hw⟩ := admissibleVelocity_exists_of_energy_lt_top ((minη κ trκ).trans_lt finite)
  have hV : AdmissibleVelocity (T ⁻¹' D) κ v := by rwa [Dpre]
  have hW : AdmissibleVelocity (T ⁻¹' D) η w := by rwa [Dpre]
  have hEq := phase_surface_ae_metric_trace_implies_weak_boundary oD bΩ ch hV hW trκ.2 trη.2
    (EventuallyEq.rfl (f := fun x ↦ ambientProbabilityLaw (g x)))
  have h1 := metric_trace_minimum_gives_weak_boundary_minimum oD bΩ ch hK neK κ hV trκ (by
    intro σ _ hσ; rw [Dpre]; exact minκ σ hσ)
  have h2 := metric_trace_minimum_gives_weak_boundary_minimum oD bΩ ch hK neK η hW trη (by
    intro σ _ hσ; rw [Dpre]; exact minη σ hσ)
  rw [Dpre] at hEq h1 h2
  have eη := trη.1
  change ∀ᵐ x ∂(volume : Measure X).restrict (T ⁻¹' D), η x Kᶜ = 0 at eη
  rw [Dpre] at eη
  exact actual_poisson_weak_boundary_uniqueness_of_highdim_reverse_holder oΩ con bΩ nD ch
    r0 sub hq hK neK cK κ η hv hw mg trκ eη hEq h1 h2 pos rh

#print axioms metric_trace_minimum_gives_weak_boundary_minimum
#print axioms actual_metric_trace_uniqueness_of_highdim_reverse_holder
end
end WassersteinHarmonicMapUniqueness
