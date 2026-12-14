import MathProofs.WassersteinReverseHolderOnlyUniqueness
import MathProofs.WassersteinAtomicBoundaryUniqueness

/-! All ambient source dimensions, conditional only on the high-dimensional
fixed-pole local L² estimate. The dimension-one branch is unconditional. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Metric
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

variable {q : ℕ} {K : Set (Coord q)}
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => ProbabilityMeasure K
local notation "Ent" => confinedPowerEnergy (K:=K) (confinedManuscriptβ q)
local notation "V" => Fin (d+1) → Phase (d+1) q → Y

theorem actual_poisson_weak_boundary_uniqueness_of_highdim_reverse_holder {Ω : Set X} (oΩ : IsOpen Ω)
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
    (rh : 2 ≤ d+1 → ∀ (Kω : Kernel (euclidSourceDomain Ω) (frontier (euclidSourceDomain Ω)))
      [IsMarkovKernel Kω], CanonicalWeakLiftKernel Kω →
      ∀ p : euclidSourceDomain Ω,
        FixedPoleSurfaceL2ReverseHolder (Ω:=euclidSourceDomain Ω) (ambientHarmonicFiber Kω p)) :
    κ =ᵐ[(volume : Measure X).restrict Ω] η := by
  cases d with
  | zero =>
      exact actual_poisson_weak_boundary_uniqueness_dimension_one oΩ con bΩ neqΩ ch
        r0 sub hq hK neK cK κ η hv hw mg trκ sη traceEq minκ minη pos
  | succ n =>
      have hn : 2 ≤ n+1+1 := by omega
      exact actual_poisson_weak_boundary_uniqueness_of_reverse_holder oΩ hn con bΩ neqΩ ch
        r0 sub hq hK neK cK κ η hv hw mg trκ sη traceEq minκ minη pos (rh hn)
#print axioms actual_poisson_weak_boundary_uniqueness_of_highdim_reverse_holder
end
end WassersteinHarmonicMapUniqueness
