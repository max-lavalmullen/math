import MathProofs.WassersteinDahlbergInputReduction
import MathProofs.WassersteinOneSidedChangeOfPole

/-! Final analytic assembly in dimension at least two. The fixed-pole
surface L² estimate is the only remaining classical harmonic-measure
estimate; no change-of-pole assumption is required. -/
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

theorem actual_poisson_weak_boundary_uniqueness_of_reverse_holder {Ω : Set X} (oΩ : IsOpen Ω)
    (hd : 2 ≤ d+1) (con : IsConnected (euclidSourceDomain Ω))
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
    (rh : ∀ (Kω : Kernel (euclidSourceDomain Ω) (frontier (euclidSourceDomain Ω)))
      [IsMarkovKernel Kω], CanonicalWeakLiftKernel Kω →
      ∀ p : euclidSourceDomain Ω,
        FixedPoleSurfaceL2ReverseHolder (Ω:=euclidSourceDomain Ω) (ambientHarmonicFiber Kω p)) :
    κ =ᵐ[(volume : Measure X).restrict Ω] η := by
  obtain ⟨harmK,hm,rep⟩ := canonical_weak_lift_kernel_exists (euclidSourceDomain_open oΩ) r0 sub
  letI : IsMarkovKernel harmK := hm
  obtain ⟨a,ha⟩ := con.nonempty
  let p : euclidSourceDomain Ω := ⟨a,ha⟩
  have cp := canonical_rigid_corkscrew_fixed_pole_upper_comparison
    (euclidSourceDomain_open oΩ) bΩ neqΩ con.isPreconnected ch r0 sub harmK rep hd p
  exact actual_poisson_weak_boundary_uniqueness_of_dahlberg_inputs oΩ con bΩ neqΩ ch
    r0 sub hq hK neK cK κ η hv hw mg trκ sη traceEq minκ minη pos rep p (rh harmK rep p) cp
#print axioms actual_poisson_weak_boundary_uniqueness_of_reverse_holder
end
end WassersteinHarmonicMapUniqueness
