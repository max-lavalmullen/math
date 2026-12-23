import MathProofs.WassersteinCommonLabelFlux

/-! Glue the exact common velocity to mixtures preserving fixed trace data
on a.e. inward segment. Identifying this trace with the intrinsic metric
Sobolev trace for every Lipschitz chart remains a separate theorem. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ} {I : Type*}

def SegmentClass (Ω : Set (Coord d)) (D : Set (Coord q)) (F : Filter I)
    (paths : Coord d → I → Coord d) (g μ : Kernel (Coord d) (Coord q)) : Prop :=
  (∀ᵐ x ∂volume.restrict Ω, SupportedLaw D (μ x)) ∧
  (∀ᵐ ξ ∂boundarySurface Ω, Tendsto
    (fun j ↦ wassersteinSquared (μ (paths ξ j)) (g ξ)) F (𝓝 0))

theorem segmentClass_equalKernel {Ω : Set (Coord d)} {D : Set (Coord q)}
    {F : Filter I} {paths : Coord d → I → Coord d}
    {g μ ν : Kernel (Coord d) (Coord q)} [IsMarkovKernel g]
    [IsMarkovKernel μ] [IsMarkovKernel ν]
    (hμ : SegmentClass Ω D F paths g μ) (hν : SegmentClass Ω D F paths g ν) :
    SegmentClass Ω D F paths g (equalKernel μ ν) := by
  constructor
  · filter_upwards [hμ.1,hν.1] with x h1 h2
    exact equalKernel_supported h1 h2
  · filter_upwards [hμ.2,hν.2] with ξ h1 h2
    exact equalKernel_inwardTrace (paths ξ) μ ν (g ξ) h1 h2

theorem commonVelocity_of_segment_minima {Ω : Set (Coord d)} {D : Set (Coord q)}
    {F : Filter I} {paths : Coord d → I → Coord d}
    {g μ ν : Kernel (Coord d) (Coord q)} [IsMarkovKernel g]
    [IsMarkovKernel μ] [IsMarkovKernel ν]
    (hΩ : volume Ω < ⊤) (hfin : dirichletEnergy Ω μ < ⊤)
    (hμ : SegmentClass Ω D F paths g μ) (hν : SegmentClass Ω D F paths g ν)
    (hminμ : ∀ (κ : Kernel (Coord d) (Coord q)) [IsMarkovKernel κ],
      SegmentClass Ω D F paths g κ → dirichletEnergy Ω μ ≤ dirichletEnergy Ω κ)
    (hminν : ∀ (κ : Kernel (Coord d) (Coord q)) [IsMarkovKernel κ],
      SegmentClass Ω D F paths g κ → dirichletEnergy Ω ν ≤ dirichletEnergy Ω κ) :
    ∃ V : Fin d → Phase d q → Coord q, (∀ i, Measurable (V i)) ∧
      AdmissibleVelocity Ω (equalKernel μ ν) V ∧ AdmissibleVelocity Ω μ V ∧
      AdmissibleVelocity Ω ν V ∧
      kineticAction Ω (equalKernel μ ν) V = dirichletEnergy Ω μ ∧
      (∀ t : WeakTest Ω q,
        (∫ z, mixtureLabel (phaseMeasure Ω μ) (phaseMeasure Ω ν) z *
            (fderiv ℝ t.ψ z (Pi.single t.i 1,0) + fderiv ℝ t.ψ z (0,V t.i z))
            ∂phaseMeasure Ω (equalKernel μ ν)) = 0) := by
  have hEq := le_antisymm (hminμ ν hν) (hminν μ hμ)
  have hmin := hminμ (equalKernel μ ν) (segmentClass_equalKernel hμ hν)
  obtain ⟨V, hm, hv, hvμ, hvν, he, _⟩ := commonVelocity_of_equalKernel_minimum hΩ hfin hEq hmin
  exact ⟨V, hm, hv, hvμ, hvν, he, fun t ↦ commonLabel_weak hΩ V hvμ t⟩

#print axioms segmentClass_equalKernel
#print axioms commonVelocity_of_segment_minima
end
end WassersteinHarmonicMapUniqueness
