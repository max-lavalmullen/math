import MathProofs.WassersteinWeakBoundaryUniquenessAssembly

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

theorem metric_trace_minimum_gives_weak_boundary_minimum {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    {a : E → ProbabilityMeasure Y} (κ : Kernel X Y) [IsMarkovKernel κ] {v : V}
    (hv : AdmissibleVelocity (T ⁻¹' Ω) κ v) (trκ : BilipAETraceClass Ω K a κ)
    (mκ : ∀ (σ : Kernel X Y) [IsMarkovKernel σ], BilipAETraceClass Ω K a σ →
       dirichletEnergy (T ⁻¹' Ω) κ ≤ dirichletEnergy (T ⁻¹' Ω) σ) :
    ∀ (σ : Kernel X Y) [IsMarkovKernel σ],
      (∀ᵐ x ∂(volume : Measure X).restrict (T ⁻¹' Ω), σ x Kᶜ = 0) →
      ∀ w : V, AdmissibleVelocity (T ⁻¹' Ω) σ w →
      PhaseSameBoundaryFunctional (T ⁻¹' Ω) κ σ v w →
      dirichletEnergy (T ⁻¹' Ω) κ ≤ dirichletEnergy (T ⁻¹' Ω) σ := by
  intro σ _ sσ w hw wEq
  obtain ⟨b,_,tb⟩ := finite_action_global_transport_trace_on_bilip_plaques oΩ bΩ ch hw hK neK sσ
  have bEq := phase_boundary_implies_bilip_surface_transport_eq oΩ bΩ ch hv hw wEq hK trκ.1 sσ trκ.2 tb
  exact mκ σ ⟨sσ,tb.congr_surface_ae bEq.symm⟩

#print axioms metric_trace_minimum_gives_weak_boundary_minimum
end
end WassersteinHarmonicMapUniqueness
