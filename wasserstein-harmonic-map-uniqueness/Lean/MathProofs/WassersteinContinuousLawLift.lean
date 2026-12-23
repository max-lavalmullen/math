import MathProofs.WassersteinContinuousLawOnInterval
import MathProofs.WassersteinConfinedMetric

/-! A compact-supported ambient curve with a.e. continuous dense moments
has a continuous representative by genuine compact probability laws. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ} {K : Set (Coord q)}
local notation "Y" => Coord q
local notation "P" => ProbabilityMeasure K

theorem continuous_compact_law_integral (hK : IsCompact K) (f : Y → ℝ) (hf : Continuous f) :
    Continuous (fun a : P ↦ ∫ y, f y ∂confinedLaw a) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let r : C(K,ℝ) := ⟨fun y ↦ f y,hf.comp continuous_subtype_val⟩
  let em := MeasurableEmbedding.subtype_coe hK.measurableSet
  have eq (a : P) : (∫ y, f y ∂confinedLaw a) = ∫ y : K, r y ∂(a : Measure K) :=
    em.integral_map f
  simp_rw [eq]
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact r)

theorem probability_interval_of_ambient_moments (hK : IsCompact K) (neK : K.Nonempty)
    {a b : ℝ} (hab : a < b) (m : ℝ → Measure Y) [pm : ∀ t, IsProbabilityMeasure (m t)]
    (sm : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc a b), m t Kᶜ = 0)
    {D : Set C(K,ℝ)} (dd : Dense D)
    (f : D → Y → ℝ) (fe : ∀ (r : D) (y : K), r.val y = f r y)
    (u : D → ℝ → ℝ) (cu : ∀ r, ContinuousOn (u r) (Icc a b))
    (test : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc a b), ∀ r : D,
      (∫ y,f r y ∂m t) = u r t) :
    ∃ β : ℝ → P, ContinuousOn β (Icc a b) ∧
      (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc a b), confinedLaw (β t) = m t) ∧
      ∀ t ∈ Icc a b, ∀ r : D, (∫ y,f r y ∂confinedLaw (β t)) = u r t := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let z : K := ⟨neK.choose,neK.choose_spec⟩
  let δ : P := ⟨Measure.dirac z,Measure.dirac.isProbabilityMeasure⟩
  let em := MeasurableEmbedding.subtype_coe hK.measurableSet
  have holds (t : ℝ) (ht : m t Kᶜ = 0) : ((m t).comap (Subtype.val : K → Y)).map Subtype.val = m t := by
    rw [map_comap_subtype_coe hK.measurableSet,
      restrict_eq_self_of_ae_mem (ae_iff.mpr ht)]
  let α (t : ℝ) : P :=
    if ht : m t Kᶜ = 0 then
      ⟨(m t).comap Subtype.val,⟨by
        have e := congrArg (fun l : Measure Y ↦ l univ) (holds t ht)
        change (((m t).comap (Subtype.val : K → Y)).map Subtype.val) univ = m t univ at e
        rwa [Measure.map_apply em.measurable MeasurableSet.univ,preimage_univ,measure_univ (μ:=m t)] at e⟩⟩ else δ
  have hα (t : ℝ) (ht : m t Kᶜ = 0) : confinedLaw (α t) = m t := by
    rw [show α t = _ from dif_pos ht]
    exact holds t ht
  have M (w : P) (r : D) : (∫ y : K, r.val y ∂(w : Measure K)) = ∫ y,f r y ∂confinedLaw w := by
    simp_rw [fe]
    exact (em.integral_map (f r)).symm
  have amt : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc a b), ∀ r : D,
      (∫ y, r.val y ∂(α t : Measure K)) = u r t := by
    filter_upwards [sm,test] with t ht hs
    intro r
    rw [M,hα t ht,hs r]
  obtain ⟨β,cβ,eq,mom⟩ := probability_interval_of_continuous_moments hab dd α u cu amt
  refine ⟨β,cβ,?_,fun t ht r ↦ (M (β t) r).symm.trans (mom t ht r)⟩
  filter_upwards [sm,eq] with t ht h
  rw [h,hα t ht]

#print axioms continuous_compact_law_integral
#print axioms probability_interval_of_ambient_moments
end
end WassersteinHarmonicMapUniqueness
