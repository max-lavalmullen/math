import MathProofs.WassersteinCommonVelocity
import MathProofs.WassersteinCouplingMixture

/-! From the shared original velocity to the labeled weak equation of §2.
The trace closure lemma is stated along the given inward segments (or any
chosen family of filters), without assuming a metric-Sobolev trace theorem. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ}

theorem commonLabel_weak {Ω : Set (Coord d)}
    {μ ν : Kernel (Coord d) (Coord q)} [IsMarkovKernel μ] [IsMarkovKernel ν]
    (hΩ : volume Ω < ⊤) (V : Fin d → Phase d q → Coord q)
    (hV : AdmissibleVelocity Ω μ V) (t : WeakTest Ω q) :
    (∫ z, mixtureLabel (phaseMeasure Ω μ) (phaseMeasure Ω ν) z *
        (fderiv ℝ t.ψ z (Pi.single t.i 1,0) + fderiv ℝ t.ψ z (0,V t.i z))
        ∂phaseMeasure Ω (equalKernel μ ν)) = 0 := by
  haveI := phaseFinite Ω μ hΩ
  haveI := phaseFinite Ω ν hΩ
  rw [phaseMeasure_equalKernel]
  have h := (mixWeight_integral (halfLaw (phaseMeasure Ω μ)) (halfLaw (phaseMeasure Ω ν))
    ((originalWeakIntegrable t hV).smul_measure (c := 1/2) (by norm_num))).2
  change (∫ z, mixtureLabel (phaseMeasure Ω μ) (phaseMeasure Ω ν) z *
      (fderiv ℝ t.ψ z (Pi.single t.i 1,0) + fderiv ℝ t.ψ z (0,V t.i z))
      ∂equalMixture (phaseMeasure Ω μ) (phaseMeasure Ω ν)) =
    _ at h
  rw [h]
  simp only [halfLaw,integral_smul_measure]
  rw [hV.2.2 t.i t.ψ t.smooth t.compact t.in_source, smul_zero]

theorem equalKernel_inwardTrace {I : Type*} {F : Filter I} (p : I → Coord d)
    (μ ν : Kernel (Coord d) (Coord q)) (g : Measure (Coord q)) [IsProbabilityMeasure g]
    (hμ : Tendsto (fun x ↦ wassersteinSquared (μ (p x)) g) F (𝓝 0))
    (hν : Tendsto (fun x ↦ wassersteinSquared (ν (p x)) g) F (𝓝 0)) :
    Tendsto (fun x ↦ wassersteinSquared (equalKernel μ ν (p x)) g) F (𝓝 0) := by
  simp only [equalKernel_apply]
  exact wassersteinSquared_equalMixture_common_trace _ _ _ hμ hν

theorem equalKernel_supported {D : Set (Coord q)}
    {μ ν : Kernel (Coord d) (Coord q)} [IsMarkovKernel μ] [IsMarkovKernel ν]
    {x : Coord d} (hμ : SupportedLaw D (μ x)) (hν : SupportedLaw D (ν x)) :
    SupportedLaw D (equalKernel μ ν x) := by
  refine ⟨inferInstance, ?_⟩
  simp [equalKernel_apply, equalMixture, halfLaw, Measure.add_apply, Measure.smul_apply, hμ.2, hν.2]

#print axioms commonLabel_weak
#print axioms equalKernel_inwardTrace
#print axioms equalKernel_supported
end
end WassersteinHarmonicMapUniqueness
