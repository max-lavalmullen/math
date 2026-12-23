import MathProofs.WassersteinSmallSetUniqueness
import MathProofs.WassersteinAtomicBoundaryControls

/-! The published uniqueness claim in ambient source dimension one.
Surface counting supplies both needed measure estimates. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Metric
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
local notation "E" => SourceEuclidean (0+1)

variable {q : ℕ} {K : Set (Coord q)}
local notation "X" => Coord (0+1)
local notation "Y" => Coord q
local notation "P" => ProbabilityMeasure K
local notation "Ent" => confinedPowerEnergy (K:=K) (confinedManuscriptβ q)
local notation "V" => Fin (0+1) → Phase (0+1) q → Y

theorem actual_poisson_weak_boundary_uniqueness_dimension_one {Ω : Set X} (oΩ : IsOpen Ω)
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
    : κ =ᵐ[(volume : Measure X).restrict Ω] η := by
  let D := euclidSourceDomain Ω
  have oD := euclidSourceDomain_open oΩ
  letI : IsFiniteMeasure (sourceSurface D) := sourceSurface_finite_of_rigid_lipschitz oD bΩ neqΩ ch
  obtain ⟨harmK,hm,rep⟩ := canonical_weak_lift_kernel_exists oD r0 sub
  letI : IsMarkovKernel harmK := hm
  obtain ⟨a,ha⟩ := con.nonempty
  let p : D := ⟨a,ha⟩
  exact actual_poisson_weak_boundary_uniqueness_of_local_small_set oΩ con bΩ neqΩ ch
    r0 sub hq hK neK cK κ η hv hw mg trκ sη traceEq minκ minη pos rep p
    (atomicSourceSurface_harmonicFiber_ac harmK p) (atomicSourceSurface_cap_small_set harmK)
#print axioms actual_poisson_weak_boundary_uniqueness_dimension_one
end
end WassersteinHarmonicMapUniqueness
