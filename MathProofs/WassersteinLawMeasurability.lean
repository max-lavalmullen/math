import MathProofs.WassersteinConfinedMetric
import MathProofs.WassersteinCompactLawSpace

/-! The Giry measurable structure sees every weakly open set of compact
target laws. In particular transport distance can be applied to measurable
law-valued maps without making a selection of optimal couplings. -/
open MeasureTheory MeasureTheory.Measure Set Filter Function TopologicalSpace
open scoped ENNReal NNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ} {K : Set (Coord q)}
local notation "P" => ProbabilityMeasure K

theorem compact_probability_opensMeasurable (hK : IsCompact K) (k0 : K.Nonempty) :
    OpensMeasurableSpace P := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : MetricSpace P := confinedWassersteinMetric hK k0
  letI : CompactSpace P := compactSpace_weak_probability
  letI : SecondCountableTopology P := inferInstance
  let ev (f : BoundedContinuousFunction K ℝ≥0) (m : P) := (∫⁻ x, (f x : ℝ≥0∞) ∂(m : Measure K)).toNNReal
  let T (f : BoundedContinuousFunction K ℝ≥0) := TopologicalSpace.induced (ev f) inferInstance
  have topo : (inferInstance : TopologicalSpace P) = ⨅ f, T f := by
    change TopologicalSpace.induced ProbabilityMeasure.toFiniteMeasure
      (TopologicalSpace.induced FiniteMeasure.toWeakDualBCNN
        (TopologicalSpace.induced (fun x : WeakDual ℝ≥0 (BoundedContinuousFunction K ℝ≥0) ↦
          fun f : BoundedContinuousFunction K ℝ≥0 ↦ x f) Pi.topologicalSpace)) = _
    rw [induced_compose, induced_compose, induced_to_pi]
    rfl
  let S : Set (Set P) := ⋃ f, {s | IsOpen[T f] s}
  have hb := isTopologicalBasis_of_subbasis (show (inferInstance : TopologicalSpace P) = generateFrom S by
    rw [topo, show generateFrom S = _ from generateFrom_iUnion_isOpen T])
  have mS : ∀ s ∈ S, MeasurableSet s := by
    intro s hs
    obtain ⟨f, hf⟩ := mem_iUnion.mp hs
    obtain ⟨v, hv, rfl⟩ := isOpen_induced_iff.mp (show IsOpen[T f] s from hf)
    have me : Measurable (ev f) :=
      ((Measure.measurable_lintegral f.continuous.measurable.coe_nnreal_ennreal).comp
        measurable_subtype_coe).ennreal_toNNReal
    exact me hv.measurableSet
  apply opensMeasurableSpace_iff_forall_measurableSet.mpr
  intro s hs
  obtain ⟨C, hC, rfl⟩ := hb.open_eq_sUnion hs
  obtain ⟨N, nN, sub, eq⟩ := isOpen_sUnion_countable C (fun u hu ↦ hb.isOpen (hC hu))
  rw [← eq]
  apply MeasurableSet.sUnion nN
  intro t ht
  obtain ⟨F, fF, rfl⟩ := hC (sub ht)
  exact fF.1.measurableSet_sInter (fun u hu ↦ mS u (fF.2 hu))

theorem confined_dist_measurable (hK : IsCompact K) (k0 : K.Nonempty) :
    Measurable (fun p : P × P ↦ confinedProbabilityDist p.1 p.2) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : MetricSpace P := confinedWassersteinMetric hK k0
  letI : CompactSpace P := compactSpace_weak_probability
  letI : OpensMeasurableSpace P := compact_probability_opensMeasurable hK k0
  exact measurable_fst.dist measurable_snd

#print axioms compact_probability_opensMeasurable
#print axioms confined_dist_measurable
end
end WassersteinHarmonicMapUniqueness
