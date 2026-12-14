import MathProofs.WassersteinGreenCandidate

/-! The canonical Green expression is Borel on all of ambient space,
including the pole's assigned value. This is independent of any
gradient regularity, integrability, or pointwise boundary definition. -/
open Set Filter MeasureTheory ProbabilityTheory
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

theorem canonicalGreenCandidate_measurable {Ω : Set E} (oΩ : IsOpen Ω)
    (κ : Kernel Ω (frontier Ω)) (p : Ω) :
    Measurable (canonicalGreenCandidate oΩ κ p) := by
  unfold canonicalGreenCandidate
  apply Measurable.sub _ (harmonicBorelExtension_measurable oΩ κ
    (fundamentalBoundaryData oΩ p).continuous.measurable)
  unfold sourceFundamentalPotential fundamentalRadialProfile
  split
  · exact (Real.measurable_log.comp ((continuous_id.sub continuous_const).norm.pow 2).measurable).neg
  · exact ((continuous_id.sub continuous_const).norm.pow 2).measurable.pow_const _

#print axioms canonicalGreenCandidate_measurable
end
end WassersteinHarmonicMapUniqueness
