import MathProofs.WassersteinMetricTraceUniquenessEndpoint
import MathProofs.WassersteinFixedPoleReverseHolderAssembly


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
theorem actual_metric_trace_uniqueness {Ω : Set X} (oΩ : IsOpen Ω)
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
    (pos : sourceSurface (euclidSourceDomain Ω) {x | confinedLaw (g x) ≪ volume} ≠ 0) :
    κ =ᵐ[(volume : Measure X).restrict Ω] η := by
  have oD := euclidSourceDomain_open oΩ
  have nD : (euclidSourceDomain Ω)ᶜ.Nonempty := by
    by_contra h
    have H : euclidSourceDomain Ω = univ := by
      simpa only [compl_compl,compl_empty] using congrArg compl (not_nonempty_iff_eq_empty.mp h)
    exact (NormedSpace.unbounded_univ ℝ E) (H ▸ bΩ)
  apply actual_metric_trace_uniqueness_of_highdim_reverse_holder oΩ con bΩ ch r0 sub
    hq hK neK cK κ η mg trκ trη finite minκ minη pos
  intro hd Kω _ rep p
  exact canonical_fixed_pole_surface_L2_reverse_holder oD bΩ nD con ch r0 sub Kω rep hd p
#print axioms actual_metric_trace_uniqueness
end
end WassersteinHarmonicMapUniqueness
