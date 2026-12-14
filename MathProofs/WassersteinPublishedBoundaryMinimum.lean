import MathProofs.WassersteinHighDimReverseHolderReduction
import MathProofs.WassersteinFixedPoleReverseHolderAssembly
import MathProofs.WassersteinPublishedTraceCorrespondence

/-! A statement of the uniqueness theorem using the vector C¹ boundary
term in the kinetic Dirichlet problem. The other model, for prescribed
Wasserstein traces, uses equality of traces surface-almost everywhere.
The positive surface measure condition is about the given trace law,
not the minimal velocity or the approximating domains. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Metric
open scoped ENNReal Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => Phase (d+1) q
local notation "V" => Fin (d+1) → P → Y

set_option maxHeartbeats 2000000 in
theorem actual_c1_boundary_term_uniqueness {Ω : Set X} (oΩ : IsOpen Ω)
    (con : IsConnected (euclidSourceDomain Ω)) (bΩ : Bornology.IsBounded (euclidSourceDomain Ω))
    (ch : HasRigidLipschitzBoundaryCharts (euclidSourceDomain Ω))
    {R : ℝ} (R0 : 0 ≤ R) (sub : euclidSourceDomain Ω ⊆ closedBall 0 R)
    {K : Set Y} (hq : 0 < q) (hK : IsCompact K) (neK : K.Nonempty) (cK : Convex ℝ K)
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    {v w : V} (hv : AdmissibleVelocity Ω κ v) (hw : AdmissibleVelocity Ω η w)
    {g : E → ProbabilityMeasure K} (mg : Measurable g)
    (trκ : BilipAETraceClass (euclidSourceDomain Ω) K (fun x ↦ ambientProbabilityLaw (g x)) κ)
    (sη : ∀ᵐ x ∂(volume : Measure X).restrict Ω, η x Kᶜ = 0)
    (traceEq : ∀ A : P → X, ContDiff ℝ 1 A →
      phaseVectorBoundaryFunctional Ω κ v A = phaseVectorBoundaryFunctional Ω η w A)
    (minκ : ∀ (σ : Kernel X Y) [IsMarkovKernel σ],
      (∀ᵐ x ∂(volume : Measure X).restrict Ω, σ x Kᶜ = 0) →
      ∀ z : V, AdmissibleVelocity Ω σ z →
      (∀ A : P → X, ContDiff ℝ 1 A →
        phaseVectorBoundaryFunctional Ω κ v A = phaseVectorBoundaryFunctional Ω σ z A) →
      dirichletEnergy Ω κ ≤ dirichletEnergy Ω σ)
    (minη : ∀ (σ : Kernel X Y) [IsMarkovKernel σ],
      (∀ᵐ x ∂(volume : Measure X).restrict Ω, σ x Kᶜ = 0) →
      ∀ z : V, AdmissibleVelocity Ω σ z →
      (∀ A : P → X, ContDiff ℝ 1 A →
        phaseVectorBoundaryFunctional Ω η w A = phaseVectorBoundaryFunctional Ω σ z A) →
      dirichletEnergy Ω η ≤ dirichletEnergy Ω σ)
    (pos : sourceSurface (euclidSourceDomain Ω) {x | confinedLaw (g x) ≪ volume} ≠ 0) :
    κ =ᵐ[(volume : Measure X).restrict Ω] η := by
  let D := euclidSourceDomain Ω
  let T := phaseCoordinatesToEuclidean (d+1)
  have oD := euclidSourceDomain_open oΩ
  have nD : Dᶜ.Nonempty := by
    by_contra h
    have eq : D = univ := by
      simpa only [compl_compl,compl_empty] using congrArg compl (not_nonempty_iff_eq_empty.mp h)
    exact (NormedSpace.unbounded_univ ℝ E) (eq ▸ bΩ)
  have bX : Bornology.IsBounded Ω := by
    have e : Ω = (T).symm '' D := by
      ext x
      change x ∈ Ω ↔ x ∈ (T).symm '' D
      constructor
      · intro hx
        exact ⟨T x,((T).symm_apply_apply x).symm ▸ hx,(T).symm_apply_apply x⟩
      · rintro ⟨y,hy,rfl⟩
        exact hy
    rw [e]
    exact (T).symm.toContinuousLinearMap.lipschitz.isBounded_image bΩ
  have sκ : ∀ᵐ x ∂(volume : Measure X).restrict Ω, κ x Kᶜ = 0 := by
    obtain ⟨a,_⟩ := trκ
    have e : T ⁻¹' D = Ω := by
      ext x
      change (T).symm (T x) ∈ Ω ↔ x ∈ Ω
      rw [(T).symm_apply_apply]
    simpa only [e] using a
  have bnd := (phase_sameBoundaryFunctional_iff_vector_c1 hv hw oΩ.measurableSet bX hK sκ sη).mpr traceEq
  refine actual_poisson_weak_boundary_uniqueness_of_highdim_reverse_holder oΩ con bΩ nD ch
    R0 sub hq hK neK cK κ η hv hw mg trκ sη bnd ?_ ?_ pos ?_
  · intro σ _ sσ z hz eq
    exact minκ σ sσ z hz ((phase_sameBoundaryFunctional_iff_vector_c1 hv hz oΩ.measurableSet bX hK sκ sσ).mp eq)
  · intro σ _ sσ z hz eq
    exact minη σ sσ z hz ((phase_sameBoundaryFunctional_iff_vector_c1 hw hz oΩ.measurableSet bX hK sη sσ).mp eq)
  · intro hd Kω _ rep p
    exact canonical_fixed_pole_surface_L2_reverse_holder oD bΩ nD con ch R0 sub Kω rep hd p

#print axioms actual_c1_boundary_term_uniqueness
end
end WassersteinHarmonicMapUniqueness
