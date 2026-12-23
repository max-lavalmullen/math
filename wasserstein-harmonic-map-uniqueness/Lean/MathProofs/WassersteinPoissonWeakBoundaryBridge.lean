import MathProofs.WassersteinConditionalPoissonUniqueness
import MathProofs.WassersteinWeakBoundaryUniquenessAssembly
import MathProofs.WassersteinCompactSmoothWeakLimit

/-! The actual harmonic-measure argument applies to the original a.e.
supported phase kernels and the prescribed weak boundary functional.
No pointwise law representative or second trace is a theorem premise. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 2500000
variable {d q : ℕ} {K : Set (Coord q)}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => ProbabilityMeasure K
local notation "T" => phaseCoordinatesToEuclidean (d+1)
local notation "Ent" => confinedPowerEnergy (K:=K) (confinedManuscriptβ q)
local notation "V" => Fin (d+1) → Phase (d+1) q → Y

theorem borel_confined_version_of_ae_supported_kernel {Ω : Set X} (oΩ : IsOpen Ω)
    (hK : IsCompact K) (neK : K.Nonempty)
    (κ : Kernel X Y) [IsMarkovKernel κ]
    (support : ∀ᵐ x ∂(volume : Measure X).restrict Ω, κ x Kᶜ = 0) :
    ∃ σ : Kernel X Y, IsMarkovKernel σ ∧ (σ =ᵐ[(volume : Measure X).restrict Ω] κ) ∧
      (∀ x, σ x Kᶜ = 0) ∧
      ∃ a : E → P, Measurable a ∧
        ∀ x ∈ euclidSourceDomain Ω, euclidSourceKernel σ x = confinedLaw (a x) := by
  obtain ⟨y,hy⟩ := neK
  obtain ⟨σ,ms,es,ss⟩ := kernel_supported_representative κ hK.measurableSet hy support
  letI := ms
  let a (x : E) : P := compactLiftLaw hK (σ ((T).symm x)) (ss _)
  have la (x : E) (_ : x ∈ euclidSourceDomain Ω) :
      euclidSourceKernel σ x = confinedLaw (a x) :=
    (confined_compact_lift_law hK (σ ((T).symm x)) (ss _)).symm
  obtain ⟨b,mb,eb⟩ := borel_confined_law_on_source oΩ hK (a 0) a σ la
  exact ⟨σ,ms,es,ss,b,mb,fun x hx ↦ (la x hx).trans (congrArg confinedLaw (eb x hx).symm)⟩

theorem actual_poisson_weak_boundary_uniqueness_of_harmonic_measure {Ω : Set X} (oΩ : IsOpen Ω)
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
    (ac : ∀ x, ambientHarmonicFiber harmK x ≪ sourceSurface (euclidSourceDomain Ω))
    (u : E → ℝ)
    (pu : ∀ x : euclidSourceDomain Ω, u x = ∫ y, Ent (g y) ∂ambientHarmonicKernel harmK x)
    (lim : HasSurfaceNontangentialTrace (euclidSourceDomain Ω) u (fun y ↦ Ent (g y))) :
    κ =ᵐ[(volume : Measure X).restrict Ω] η := by
  let D := euclidSourceDomain Ω
  have oD := euclidSourceDomain_open oΩ
  obtain ⟨gη,_,tgη⟩ := finite_action_global_transport_trace_on_bilip_plaques oD bΩ ch hw hK neK sη
  have beq := phase_boundary_implies_bilip_surface_transport_eq oD bΩ ch hv hw traceEq
    hK trκ.1 sη trκ.2 tgη
  have tη : MetricTraceOnBilipPlaques D η (fun x ↦ ambientProbabilityLaw (g x)) :=
    tgη.congr_surface_ae beq.symm
  have mκ := weak_boundary_minimum_gives_ae_trace_minimum oD bΩ ch κ hv trκ.2 minκ
  have mη := weak_boundary_minimum_gives_ae_trace_minimum oD bΩ ch η hw tη minη
  obtain ⟨κ',mk,ek,sk,a,ma,ka⟩ := borel_confined_version_of_ae_supported_kernel oΩ hK neK κ trκ.1
  obtain ⟨η',me,ee,se,b,mb,kb⟩ := borel_confined_version_of_ae_supported_kernel oΩ hK neK η sη
  letI := mk
  letI := me
  have dk := dirichletEnergy_congr_kernel_ae ek
  have de := dirichletEnergy_congr_kernel_ae ee
  have Tκ : BilipAETraceClass D K (fun x ↦ ambientProbabilityLaw (g x)) κ' :=
    ⟨ae_of_all _ sk,(bilip_metric_trace_congr_kernel_ae oD ek).mpr trκ.2⟩
  have Tη : BilipAETraceClass D K (fun x ↦ ambientProbabilityLaw (g x)) η' :=
    ⟨ae_of_all _ se,(bilip_metric_trace_congr_kernel_ae oD ee).mpr tη⟩
  have eq := actual_poisson_kinetic_uniqueness_of_harmonic_measure oΩ con bΩ neqΩ ch r0 sub
    hq hK neK cK κ' η' (dk.trans_lt ((dirichletEnergy_le_action hv).trans_lt hv.2.1))
    ma mb mg ka kb Tκ Tη
    (fun σ _ tr ↦ dk.le.trans (mκ σ tr))
    (fun σ _ tr ↦ de.le.trans (mη σ tr))
    pos rep ac u pu lim
  exact Filter.EventuallyEq.trans ek.symm (Filter.EventuallyEq.trans eq ee)

#print axioms borel_confined_version_of_ae_supported_kernel
#print axioms actual_poisson_weak_boundary_uniqueness_of_harmonic_measure
end
end WassersteinHarmonicMapUniqueness
