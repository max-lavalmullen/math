import MathProofs.WassersteinMetricMinimumWeakEquivalence
import MathProofs.WassersteinPublishedTraceCorrespondence
import MathProofs.WassersteinPhaseBoundaryIntrinsic

/-! Coincidence of the minimizer classes: prescribing the same
Wasserstein boundary trace and prescribing the same C¹ vector boundary
functional give exactly the same finite-energy competitors. Thus the
metric-trace and boundary-functional uniqueness statements use the
published Dirichlet admissible class. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => Phase (d+1) q
local notation "V" => Fin (d+1) → P → Y
local notation "T" => phaseCoordinatesToEuclidean (d+1)

set_option maxHeartbeats 2000000 in
theorem published_metric_and_vector_boundary_minimization_iff
    {Ω : Set E} (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω)
    (ch : HasRigidLipschitzBoundaryCharts Ω)
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    {a : E → ProbabilityMeasure Y}
    (κ : Kernel X Y) [IsMarkovKernel κ] {v : V}
    (hv : AdmissibleVelocity (T ⁻¹' Ω) κ v)
    (trκ : BilipAETraceClass Ω K a κ) :
    (∀ (σ : Kernel X Y) [IsMarkovKernel σ], BilipAETraceClass Ω K a σ →
      dirichletEnergy (T ⁻¹' Ω) κ ≤ dirichletEnergy (T ⁻¹' Ω) σ) ↔
    (∀ (σ : Kernel X Y) [IsMarkovKernel σ],
      (∀ᵐ x ∂(volume : Measure X).restrict (T ⁻¹' Ω), σ x Kᶜ = 0) →
      ∀ w : V, AdmissibleVelocity (T ⁻¹' Ω) σ w →
      (∀ A : P → X, ContDiff ℝ 1 A →
        phaseVectorBoundaryFunctional (T ⁻¹' Ω) κ v A =
          phaseVectorBoundaryFunctional (T ⁻¹' Ω) σ w A) →
      dirichletEnergy (T ⁻¹' Ω) κ ≤ dirichletEnergy (T ⁻¹' Ω) σ) := by
  constructor
  · intro m σ _ sσ w hw e
    obtain ⟨b,_,tb⟩ := finite_action_global_transport_trace_on_bilip_plaques oΩ bΩ ch hw hK neK sσ
    have eq := (kinetic_boundary_c1_iff_surface_transport_trace oΩ bΩ ch hK hv hw trκ.1 sσ trκ.2 tb).mp e
    exact m σ ⟨sσ,tb.congr_surface_ae eq.symm⟩
  · intro m σ _ ts
    by_cases ft : dirichletEnergy (T ⁻¹' Ω) σ < ⊤
    · obtain ⟨w,hw⟩ := (dirichletEnergy_finite_iff).mp ft
      exact m σ ts.1 w hw
        ((kinetic_boundary_c1_iff_surface_transport_trace oΩ bΩ ch hK hv hw trκ.1 ts.1 trκ.2 ts.2).mpr
          EventuallyEq.rfl)
    · rw [top_unique (not_lt.mp ft)]
      exact le_top

#print axioms published_metric_and_vector_boundary_minimization_iff
end
end WassersteinHarmonicMapUniqueness
