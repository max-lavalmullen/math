import MathProofs.WassersteinConfinedJacobianReduction
import MathProofs.WassersteinEVIIntegratedFamily
import MathProofs.WassersteinEVICompactSemigroup

/-! For the exact confined power energy and quadratic cost, the
integrated EVI follows from regular optimal-map Jacobian input. -/
open MeasureTheory Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ} {K : Set (Coord q)}

theorem confined_manuscript_integrated_EVI_of_jacobians
    (hq : 0 < q) (hK : IsCompact K) (k0 : K.Nonempty) (cK : Convex ℝ K)
    (jac : ConfinedRegularJacobianInput cK) :
    ∃ S : ℝ → ProbabilityMeasure K → ProbabilityMeasure K,
      (∀ a, Continuous (fun t ↦ S t a)) ∧ (∀ a, S 0 a = a) ∧
      IntegratedEVI (fun a b ↦ confinedProbabilityDist a b^2)
        (confinedPowerEnergy (confinedManuscriptβ q)) S := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : CompactSpace (ProbabilityMeasure K) := compactSpace_weak_probability
  letI : MetricSpace (ProbabilityMeasure K) := confinedWassersteinMetric hK k0
  obtain ⟨b0,b1,_⟩ := confinedManuscriptβ_bounds hq
  let β := confinedManuscriptβ q
  let R := ((volume : Measure (Coord q)).real K)^(1-β)
  have R0 : 0 ≤ R := Real.rpow_nonneg measureReal_nonneg _
  have spread (u v : ProbabilityMeasure K) : confinedPowerEnergy β u-confinedPowerEnergy β v ≤ R := by
    have A := (confinedPowerEnergy_bounds b0 b1 hK u).2
    have B := (confinedPowerEnergy_bounds b0 b1 hK v).1
    change -R ≤ confinedPowerEnergy β v at B
    linarith
  exact compact_common_base_has_integrated_EVI
    (confined_manuscript_common_base_of_regular_jacobians hq hK k0 cK jac)
    (confined_powerEntropy_lowerSemicontinuous b0 b1 hK) R0 spread

theorem confined_manuscript_EVI_semigroup_of_jacobians
    (hq : 0 < q) (hK : IsCompact K) (k0 : K.Nonempty) (cK : Convex ℝ K)
    (jac : ConfinedRegularJacobianInput cK) :
    ∃ S : ℝ → ProbabilityMeasure K → ProbabilityMeasure K,
      (∀ a, Continuous (fun t ↦ S t a)) ∧ (∀ a, S 0 a = a) ∧
      IntegratedEVI (fun a b ↦ confinedProbabilityDist a b^2)
        (confinedPowerEnergy (confinedManuscriptβ q)) S ∧
      (∀ t ≥ (0:ℝ), ∀ a b, confinedProbabilityDist (S t a) (S t b) ≤ confinedProbabilityDist a b) ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ a, S (s+t) a = S s (S t a)) ∧
      ∀ a, AntitoneOn (fun t ↦ confinedPowerEnergy (confinedManuscriptβ q) (S t a)) (Ici 0) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : CompactSpace (ProbabilityMeasure K) := compactSpace_weak_probability
  letI : MetricSpace (ProbabilityMeasure K) := confinedWassersteinMetric hK k0
  obtain ⟨b0,b1,_⟩ := confinedManuscriptβ_bounds hq
  let β := confinedManuscriptβ q
  let R := ((volume : Measure (Coord q)).real K)^(1-β)
  have R0 : 0 ≤ R := Real.rpow_nonneg measureReal_nonneg _
  have spread (u v : ProbabilityMeasure K) : confinedPowerEnergy β u-confinedPowerEnergy β v ≤ R := by
    have A := (confinedPowerEnergy_bounds b0 b1 hK u).2
    have B := (confinedPowerEnergy_bounds b0 b1 hK v).1
    change -R ≤ confinedPowerEnergy β v at B
    linarith
  exact compact_common_base_has_EVI_semigroup
    (confined_manuscript_common_base_of_regular_jacobians hq hK k0 cK jac)
    (confined_powerEntropy_lowerSemicontinuous b0 b1 hK) R0 spread

#print axioms confined_manuscript_integrated_EVI_of_jacobians
#print axioms confined_manuscript_EVI_semigroup_of_jacobians
end
end WassersteinHarmonicMapUniqueness
