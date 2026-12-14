import MathProofs.WassersteinPoissonCapUniqueness
import MathProofs.WassersteinCanonicalExteriorTail

/-! General Lipschitz source uniqueness after the exterior-cap estimate
is proved. The remaining inputs are one-pole surface dominance and
moving-cap small-set control, not boundary convergence assumptions. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 2100000
variable {d q : ℕ} {K : Set (Coord q)}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => ProbabilityMeasure K
local notation "Ent" => confinedPowerEnergy (K:=K) (confinedManuscriptβ q)
local notation "V" => Fin (d+1) → Phase (d+1) q → Y

theorem actual_poisson_weak_boundary_uniqueness_of_local_small_set {Ω : Set X} (oΩ : IsOpen Ω)
    (con : IsConnected (euclidSourceDomain Ω))
    (bΩ : Bornology.IsBounded (euclidSourceDomain Ω))
    (neqΩ : (euclidSourceDomain Ω)ᶜ.Nonempty)
    (ch : HasRigidLipschitzBoundaryCharts (euclidSourceDomain Ω))
    {R : ℝ} (r0 : 0 ≤ R) (sub : euclidSourceDomain Ω ⊆ Metric.closedBall 0 R)
    (hq : 0 < q) (hK : IsCompact K) (neK : K.Nonempty) (cK : Convex ℝ K)
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    {v w : V} (hv : AdmissibleVelocity Ω κ v) (hw : AdmissibleVelocity Ω η w)
    {g : E → P} (mg : Measurable g)
    (trκ : BilipAETraceClass (euclidSourceDomain Ω) K (fun x ↦ ambientProbabilityLaw (g x)) κ)
    (sη : ∀ᵐ x ∂(volume : Measure X).restrict Ω, η x Kᶜ = 0)
    (traceEq : PhaseSameBoundaryFunctional Ω κ η v w)
    (minκ : ∀ (σ : Kernel X Y) [IsMarkovKernel σ],
      (∀ᵐ x ∂(volume : Measure X).restrict Ω, σ x Kᶜ = 0) →
      ∀ z : V, AdmissibleVelocity Ω σ z → PhaseSameBoundaryFunctional Ω κ σ v z →
        dirichletEnergy Ω κ ≤ dirichletEnergy Ω σ)
    (minη : ∀ (σ : Kernel X Y) [IsMarkovKernel σ],
      (∀ᵐ x ∂(volume : Measure X).restrict Ω, σ x Kᶜ = 0) →
      ∀ z : V, AdmissibleVelocity Ω σ z → PhaseSameBoundaryFunctional Ω η σ w z →
        dirichletEnergy Ω η ≤ dirichletEnergy Ω σ)
    (pos : sourceSurface (euclidSourceDomain Ω) {x | confinedLaw (g x) ≪ volume} ≠ 0)
    {harmK : Kernel (euclidSourceDomain Ω) (frontier (euclidSourceDomain Ω))} [IsMarkovKernel harmK]
    (rep : CanonicalWeakLiftKernel harmK)
    (p : euclidSourceDomain Ω)
    (acp : ambientHarmonicFiber harmK p ≪ sourceSurface (euclidSourceDomain Ω))
    (loc : NontangentialCapSmallSetControl harmK) :
    κ =ᵐ[(volume : Measure X).restrict Ω] η := by
  have tail := canonical_rigid_nontangential_cap_tail (euclidSourceDomain_open oΩ)
    bΩ ch r0 sub harmK rep
  exact actual_poisson_weak_boundary_uniqueness_of_cap_estimates oΩ con bΩ neqΩ ch
    r0 sub hq hK neK cK κ η hv hw mg trκ sη traceEq minκ minη pos rep p acp tail loc

#print axioms actual_poisson_weak_boundary_uniqueness_of_local_small_set
end
end WassersteinHarmonicMapUniqueness
