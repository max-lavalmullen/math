import MathProofs.WassersteinCanonicalSurfaceSupport

/-! In source dimension one the surface measure is counting measure
on the frontier. The two analytic inputs are then automatic, without
a reverse Hölder theorem or a change of pole. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
local notation "E" => SourceEuclidean (0+1)

theorem atomicSourceSurface_one_le_inter {Ω J : Set E} (Jm : MeasurableSet J)
    (h : (J ∩ frontier Ω).Nonempty) : 1 ≤ sourceSurface (d:=0) Ω J := by
  rw [sourceSurface,Measure.restrict_apply Jm,Nat.cast_zero]
  exact Measure.one_le_hausdorffMeasure_zero_of_nonempty h

theorem atomicSourceSurface_ac_of_supported {Ω : Set E} {μ : Measure E}
    (hμ : μ (frontier Ω)ᶜ = 0) :
    μ ≪ sourceSurface (d:=0) Ω := by
  apply AbsolutelyContinuous.mk
  intro J Jm J0
  apply measure_mono_null _ hμ
  intro x xJ xΩ
  have h := atomicSourceSurface_one_le_inter Jm ⟨x,xJ,xΩ⟩
  rw [J0] at h
  exact (not_le_of_gt zero_lt_one) h

theorem atomicSourceSurface_harmonicFiber_ac {Ω : Set E} (κ : Kernel Ω (frontier Ω)) (p : Ω) :
    ambientHarmonicFiber κ p ≪ sourceSurface (d:=0) Ω :=
  atomicSourceSurface_ac_of_supported (ambientHarmonicFiber_supported_frontier κ p)

set_option maxHeartbeats 1000000 in
theorem atomicSourceSurface_small_set {Ω : Set E} [IsFiniteMeasure (sourceSurface (d:=0) Ω)]
    {μ : Measure E} (hμ : μ (frontier Ω)ᶜ = 0) {D J : Set E} (Dm : MeasurableSet D)
    (Jm : MeasurableSet J) {y : E} (hy : y ∈ frontier Ω) (yD : y ∈ D)
    (ratio : (sourceSurface (d:=0) Ω).real J / (sourceSurface (d:=0) Ω).real D <
      ((sourceSurface (d:=0) Ω).real univ+1)⁻¹) :
    μ J = 0 := by
  let σ := sourceSurface (d:=0) Ω
  let S := σ.real univ
  have S0 : 0 ≤ S := measureReal_nonneg
  have hD : 1 ≤ σ.real D := by
    have h := atomicSourceSurface_one_le_inter Dm ⟨y,yD,hy⟩
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (measure_ne_top σ D) h
  have eD : 0 < σ.real D := zero_lt_one.trans_le hD
  have sD : σ.real D ≤ S := measureReal_mono (subset_univ _)
  apply measure_mono_null _ hμ
  intro z zJ zΩ
  have h := atomicSourceSurface_one_le_inter Jm ⟨z,zJ,zΩ⟩
  have hJ : 1 ≤ σ.real J := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (measure_ne_top σ J) h
  change σ.real J / σ.real D < (S+1)⁻¹ at ratio
  have bd := (div_lt_iff₀ eD).mp ratio
  have bad : σ.real J*(S+1) < σ.real D := by
    apply (lt_div_iff₀ (by positivity : 0 < S+1)).mp
    simpa only [div_eq_mul_inv,mul_comm] using bd
  nlinarith only [hJ,sD,S0,bad,mul_nonneg (sub_nonneg.mpr hJ) (by positivity : 0≤S+1)]

#print axioms atomicSourceSurface_harmonicFiber_ac
#print axioms atomicSourceSurface_small_set
end
end WassersteinHarmonicMapUniqueness
