import MathProofs.WassersteinPoissonNontangentialCriterion
import MathProofs.WassersteinCanonicalKernelTransfer
import MathProofs.WassersteinLipschitzSurfaceFinite
import MathProofs.WassersteinPoissonWeakBoundaryBridge

/-! Exact weak boundary uniqueness reduced to one pole of the canonical
harmonic kernel and two quantitative cap estimates. The pointwise
Borel nontangential boundary limit is proved, not taken as a premise. -/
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

theorem actual_poisson_weak_boundary_uniqueness_of_cap_estimates {Ω : Set X} (oΩ : IsOpen Ω)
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
    (tail : NontangentialCapTail harmK) (loc : NontangentialCapSmallSetControl harmK) :
    κ =ᵐ[(volume : Measure X).restrict Ω] η := by
  let D := euclidSourceDomain Ω
  have oD := euclidSourceDomain_open oΩ
  letI := sourceSurface_finite_of_rigid_lipschitz oD bΩ neqΩ ch
  have ac := ((canonical_surface_absoluteContinuity_one_pole oD con.isPreconnected r0 sub
    harmK rep p).1).mpr acp
  let F (x : E) := Ent (g x)
  letI : OpensMeasurableSpace P := compact_probability_opensMeasurable hK neK
  obtain ⟨b0,b1,_⟩ := confinedManuscriptβ_bounds hq
  have mF : Measurable F := (confined_powerEntropy_lowerSemicontinuous b0 b1 hK).measurable.comp mg
  let C := ((volume : Measure Y).real K)^(1-confinedManuscriptβ q)
  have bF (x : E) : ‖F x‖ ≤ C := by
    obtain ⟨lo,hi⟩ := confinedPowerEnergy_bounds b0 b1 hK (g x)
    change ‖Ent (g x)‖ ≤ _
    rw [Real.norm_of_nonpos hi]
    exact neg_le.mp lo
  let u (x : E) := ∫ y, F y ∂extendedAmbientHarmonicFiber harmK x
  have pu (x : D) : u x = ∫ y, Ent (g y) ∂ambientHarmonicKernel harmK x := by
    change (∫ y, F y ∂extendedAmbientHarmonicFiber harmK (x:E)) = _
    rw [extendedAmbientHarmonicFiber,dif_pos x.property,ambientHarmonicKernel_apply]
  have lim := nontangential_poisson_values_of_cap_estimates oD harmK tail loc mF bF pu
  exact actual_poisson_weak_boundary_uniqueness_of_harmonic_measure oΩ con bΩ neqΩ ch
    r0 sub hq hK neK cK κ η hv hw mg trκ sη traceEq minκ minη pos rep ac u pu lim

#print axioms actual_poisson_weak_boundary_uniqueness_of_cap_estimates
end
end WassersteinHarmonicMapUniqueness
