import MathProofs.WassersteinConcretePoissonComparison
import MathProofs.WassersteinKineticAEMinima

/-! For two confined trace-class minimizers, the same canonical
Poisson envelope controls both. The two separate classical
harmonic-measure inputs are kept explicit. -/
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
local notation "ℒ" => (volume : Measure E)
local notation "Ent" => confinedPowerEnergy (K:=K) (confinedManuscriptβ q)

theorem actual_poisson_kinetic_uniqueness_of_harmonic_measure {Ω : Set X} (oΩ : IsOpen Ω)
    (con : IsConnected (euclidSourceDomain Ω))
    (bΩ : Bornology.IsBounded (euclidSourceDomain Ω))
    (neqΩ : (euclidSourceDomain Ω)ᶜ.Nonempty)
    (ch : HasRigidLipschitzBoundaryCharts (euclidSourceDomain Ω))
    {R : ℝ} (r0 : 0 ≤ R) (sub : euclidSourceDomain Ω ⊆ Metric.closedBall 0 R)
    (hq : 0 < q) (hK : IsCompact K) (neK : K.Nonempty) (cK : Convex ℝ K)
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    (finE : dirichletEnergy Ω κ < ⊤)
    {a b g : E → P} (ma : Measurable a) (mb : Measurable b) (mg : Measurable g)
    (ka : ∀ x ∈ euclidSourceDomain Ω, euclidSourceKernel κ x = confinedLaw (a x))
    (kb : ∀ x ∈ euclidSourceDomain Ω, euclidSourceKernel η x = confinedLaw (b x))
    (trκ : BilipAETraceClass (euclidSourceDomain Ω) K (fun x ↦ ambientProbabilityLaw (g x)) κ)
    (trη : BilipAETraceClass (euclidSourceDomain Ω) K (fun x ↦ ambientProbabilityLaw (g x)) η)
    (minκ : ∀ (σ : Kernel X Y) [IsMarkovKernel σ],
      BilipAETraceClass (euclidSourceDomain Ω) K (fun x ↦ ambientProbabilityLaw (g x)) σ →
      dirichletEnergy Ω κ ≤ dirichletEnergy Ω σ)
    (minη : ∀ (σ : Kernel X Y) [IsMarkovKernel σ],
      BilipAETraceClass (euclidSourceDomain Ω) K (fun x ↦ ambientProbabilityLaw (g x)) σ →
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
  have finη := (minη κ trκ).trans_lt finE
  have A := actual_poisson_ae_entropy_envelope oΩ bΩ neqΩ ch r0 sub finE hq hK neK cK
    ma mg ka trκ.2 minκ rep ac
  have B := actual_poisson_ae_entropy_envelope oΩ bΩ neqΩ ch r0 sub finη hq hK neK cK
    mb mg kb trη.2 minη rep ac
  have μ : MeasurePreserving T ((volume : Measure X).restrict Ω) ((ℒ).restrict D) :=
    (phase_coordinate_measurePreserving (d:=d+1)).restrict_preimage oD.measurableSet
  have cmp : ∀ᵐ x ∂(volume : Measure X).restrict Ω,
      powerEntropy (confinedManuscriptβ q) (κ x) ≤ u (T x) ∧
        powerEntropy (confinedManuscriptβ q) (η x) ≤ u (T x) := by
    filter_upwards [μ.quasiMeasurePreserving.ae A,μ.quasiMeasurePreserving.ae B,
      ae_restrict_mem oΩ.measurableSet] with x h₁ h₂ hx
    have p : T x ∈ D := hx
    have ka' : κ x = confinedLaw (a (T x)) := ka (T x) p
    have kb' : η x = confinedLaw (b (T x)) := kb (T x) p
    rw [ka',kb',pu ⟨T x,p⟩]
    exact ⟨h₁ p,h₂ p⟩
  obtain ⟨b0,b1,_⟩ := confinedManuscriptβ_bounds hq
  exact kinetic_uniqueness_of_ae_entropy_nontangential_envelope oD con bΩ neqΩ ch neK hK cK
    κ η trκ trη finE minκ minη pos b0 b1 u cmp lim

#print axioms actual_poisson_kinetic_uniqueness_of_harmonic_measure
end
end WassersteinHarmonicMapUniqueness
