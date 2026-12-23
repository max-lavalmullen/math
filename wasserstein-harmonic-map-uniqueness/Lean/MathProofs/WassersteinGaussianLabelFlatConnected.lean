import MathProofs.WassersteinGaussianLabelFlatLocal
import MathProofs.WassersteinWeakLabelConstant

/-! Exact connected-source conclusion of the manuscript's
renormalization argument for the unsmoothed Radon–Nikodym label. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff NNReal ENNReal BigOperators Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1500000

theorem rawSourceLabelStatistic_ae_constant {d q : ℕ} {Ω : Set (Coord d)}
    (hΩ : IsOpen Ω) (hcon : IsConnected Ω)
    (μ ν : Kernel (Coord d) (Coord q)) [IsMarkovKernel μ] [IsMarkovKernel ν]
    [IsFiniteMeasure (phaseMeasure Ω μ)] [IsFiniteMeasure (phaseMeasure Ω (equalKernel μ ν))]
    {S : Set (Coord q)} (hn : S.Nonempty) (hS : IsCompact S) (cS : Convex ℝ S)
    (cM : ∀ x, equalKernel μ ν x Sᶜ = 0) (cμ : ∀ x, μ x Sᶜ = 0)
    (hMin : InteriorKineticMinimum Ω S (equalKernel μ ν))
    {v : Fin d → Phase d q → Coord q}
    (hv : AdmissibleVelocity Ω μ v) (hm : AdmissibleVelocity Ω (equalKernel μ ν) v)
    (hvMin : kineticAction Ω (equalKernel μ ν) v = dirichletEnergy Ω (equalKernel μ ν))
    (mv : ∀ i, Measurable (v i)) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict Ω, rawSourceLabelStatistic μ ν x = c := by
  have lg : LocallyIntegrable (rawSourceLabelStatistic μ ν) volume :=
    (locallyIntegrable_const (1:ℝ)).mono (rawSourceLabelStatistic_measurable μ ν).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        obtain ⟨a,b⟩ := rawSourceLabelStatistic_bound μ ν x
        simpa only [Real.norm_eq_abs,abs_of_nonneg a,abs_one] using b)
  apply weakCoordinateZero_ae_constant_of_locallyIntegrable hΩ hcon lg
  intro i ψ hψ pc ps
  obtain ⟨δ,δ0,δΩ⟩ := pc.isCompact.exists_cthickening_subset_open hΩ ps
  let U := Metric.thickening δ (tsupport ψ)
  have UI : closure U ⊆ Metric.cthickening δ (tsupport ψ) :=
    Metric.closure_thickening_subset_cthickening _ _
  have hU : IsCompact (closure U) := pc.isCompact.cthickening.of_isClosed_subset isClosed_closure UI
  exact rawSourceLabelStatistic_weakCoordinateZero_local hΩ Metric.isOpen_thickening hU (UI.trans δΩ)
    μ ν hn hS cS cM cμ hMin hv hm hvMin mv i ψ hψ pc (Metric.self_subset_thickening δ0 _)

#print axioms rawSourceLabelStatistic_ae_constant
end
end WassersteinHarmonicMapUniqueness
