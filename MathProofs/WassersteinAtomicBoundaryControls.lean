import MathProofs.WassersteinAtomicBoundaryControlCore
import MathProofs.WassersteinPoissonNontangentialCriterion

open Set Filter Metric MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
local notation "E" => SourceEuclidean (0+1)

theorem atomicSourceSurface_cap_small_set {Ω : Set E} [IsFiniteMeasure (sourceSurface (d:=0) Ω)]
    (κ : Kernel Ω (frontier Ω)) : NontangentialCapSmallSetControl (d:=0) κ := by
  let σ := sourceSurface (d:=0) Ω
  let S := σ.real univ
  have S0 : 0 ≤ S := measureReal_nonneg
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
  intro M M0 A A0 γ γ0
  refine ⟨(S+1)⁻¹, by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  let D := nontangentialCap y x A
  have Dm : MeasurableSet D := isClosed_closedBall.measurableSet
  have yD : y ∈ D := mem_closedBall_self (mul_nonneg A0.le dist_nonneg)
  intro J Jm JD ratio
  rw [extendedAmbientHarmonicFiber,dif_pos hx.1]
  have e := atomicSourceSurface_small_set (ambientHarmonicFiber_supported_frontier κ ⟨x,hx.1⟩)
    Dm Jm hy yD ratio
  simpa [measureReal_def,e] using γ0

#print axioms atomicSourceSurface_cap_small_set
end
end WassersteinHarmonicMapUniqueness
