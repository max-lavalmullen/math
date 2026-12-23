import MathProofs.WassersteinGlobalSobolevTrace
import MathProofs.WassersteinPhaseBoundaryIntrinsic
import MathProofs.WassersteinPhaseSurfaceChartConverse
import MathProofs.WassersteinGlobalTransportTraceOnBilipPlaques
import MathProofs.WassersteinBilipTransportBoundary

/-! The trace interface in the kinetic Dirichlet problem. For finite-action
kernels on a bounded Lipschitz domain, equality of the vector C¹ boundary
terms is exactly equality surface-almost everywhere of the Wasserstein
trace. The boundary term is independent of the chosen admissible velocity. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => Phase (d+1) q
local notation "T" => phaseCoordinatesToEuclidean (d+1)

theorem kinetic_boundary_c1_iff_surface_transport_trace
    {Ω : Set E} (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω)
    (ch : HasRigidLipschitzBoundaryCharts Ω) {K : Set Y} (hK : IsCompact K)
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    {v w : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity (T ⁻¹' Ω) κ v) (hw : AdmissibleVelocity (T ⁻¹' Ω) η w)
    (sκ : ∀ᵐ x ∂(volume.restrict (T ⁻¹' Ω)), κ x Kᶜ = 0)
    (sη : ∀ᵐ x ∂(volume.restrict (T ⁻¹' Ω)), η x Kᶜ = 0)
    {a b : E → ProbabilityMeasure Y}
    (ta : MetricTraceOnBilipPlaques Ω κ a) (tb : MetricTraceOnBilipPlaques Ω η b) :
    (∀ A : P → X, ContDiff ℝ 1 A →
      phaseVectorBoundaryFunctional (T ⁻¹' Ω) κ v A =
        phaseVectorBoundaryFunctional (T ⁻¹' Ω) η w A) ↔
      a =ᵐ[sourceSurface Ω] b := by
  let U := T ⁻¹' Ω
  have mU : MeasurableSet U := oΩ.measurableSet.preimage (T).continuous.measurable
  have eU : U = (T).symm '' Ω := by
    ext x
    constructor
    · intro hx
      exact ⟨T x,hx,(T).symm_apply_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      change T ((T).symm y) ∈ Ω
      simpa only [(T).apply_symm_apply] using hy
  have bU : Bornology.IsBounded U := by
    rw [eU]
    exact (T).symm.toContinuousLinearMap.lipschitz.isBounded_image bΩ
  have C := phase_sameBoundaryFunctional_iff_vector_c1 hv hw mU bU hK sκ sη
  constructor
  · intro h
    exact phase_boundary_implies_bilip_surface_transport_eq oΩ bΩ ch hv hw (C.mpr h) hK sκ sη ta tb
  · intro h
    exact C.mp (phase_surface_ae_metric_trace_implies_weak_boundary oΩ bΩ ch hv hw ta tb h)

#print axioms kinetic_boundary_c1_iff_surface_transport_trace
end
end WassersteinHarmonicMapUniqueness
