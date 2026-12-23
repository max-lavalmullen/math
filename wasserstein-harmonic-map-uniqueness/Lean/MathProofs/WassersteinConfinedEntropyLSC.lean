import MathProofs.WassersteinPowerAffinityGeneral
import MathProofs.WassersteinPowerEntropySemicont
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Lower semicontinuity of the confined power entropy at arbitrary laws,
including singular limits. Add an arbitrarily small amount of the limit
law to the reference measure, use the already-verified AC-limits theorem,
and remove the perturbation by quantitative affinity bounds. -/
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

theorem compact_powerAffinity_eventually_lt_general {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (μ : ProbabilityMeasure X) (μs : ℕ → ProbabilityMeasure X)
    (ν : Measure X) [IsFiniteMeasure ν] (hw : Tendsto μs atTop (𝓝 μ))
    (b : ℝ) (hb : cellAffinityReal β (μ : Measure X) ν univ < b) :
    ∀ᶠ n in atTop, cellAffinityReal β (μs n : Measure X) ν univ < b := by
  let δ := b-cellAffinityReal β (μ : Measure X) ν univ
  have d0 : 0 < δ := sub_pos.mpr hb
  let γ := 1-β
  have g0 : 0 < γ := sub_pos.mpr hβ'
  have cts := Real.continuous_rpow_const g0.le
  have lim : Tendsto (fun t : ℝ ↦ t^γ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have L : Tendsto (fun t : ℝ ↦ t^γ) (𝓝[>] (0:ℝ)) (𝓝 ((0:ℝ)^γ)) :=
      cts.continuousAt.continuousWithinAt
    simpa only [Real.zero_rpow g0.ne'] using L
  have pos : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨c,cp,cs⟩ := (pos.and (lim.eventually_lt_const d0)).exists
  let c' : ℝ≥0 := ⟨c,cp.le⟩
  let ν' := ν + c' • (μ : Measure X)
  have acs : (μ : Measure X) ≪ c' • (μ : Measure X) := by
    apply Measure.AbsolutelyContinuous.mk
    intro A _ hz
    rw [Measure.coe_nnreal_smul_apply,mul_eq_zero] at hz
    have nc : (c' : ℝ≥0∞) ≠ 0 := by
      intro hh
      have h := congrArg ENNReal.toReal hh
      exact cp.ne' (by simpa [c'] using h)
    exact hz.resolve_left nc
  have ac : (μ : Measure X) ≪ ν' :=
    acs.trans ((show c' • (μ : Measure X) ≤ ν' from Measure.le_add_left le_rfl).absolutelyContinuous)
  have small : cellAffinityReal β (μ : Measure X) (c' • (μ : Measure X)) univ < δ := by
    refine (cellAffinityReal_le hβ hβ' _ _ _).trans_lt ?_
    have eq : (c' • (μ : Measure X)).real univ = c := by
      rw [measureReal_def,Measure.coe_nnreal_smul_apply,measure_univ,mul_one,ENNReal.coe_toReal]
      rfl
    rw [cellWeight,eq]
    simpa only [measureReal_def,measure_univ,ENNReal.toReal_one,Real.one_rpow,one_mul,γ] using cs
  have mid : cellAffinityReal β (μ : Measure X) ν' univ < b := by
    have h := (cellAffinityReal_add_right_bounds hβ hβ' (μ : Measure X) ν
      (c' • (μ : Measure X))).2
    have H := h.trans_lt (add_lt_add_left small (cellAffinityReal β (μ : Measure X) ν univ))
    change cellAffinityReal β (μ : Measure X) ν' univ < _ at H
    linarith only [H]
  filter_upwards [compact_powerAffinity_eventually_lt hβ hβ' μ μs ν' hw ac b mid] with n hn
  exact ((cellAffinityReal_add_right_bounds hβ hβ' (μs n : Measure X) ν
    (c' • (μ : Measure X))).1).trans_lt hn

theorem compact_negative_power_affinity_lowerSemicontinuous {β : ℝ}
    (hβ : 0 < β) (hβ' : β < 1) (ν : Measure X) [IsFiniteMeasure ν] :
    LowerSemicontinuous (fun μ : ProbabilityMeasure X ↦ -cellAffinityReal β (μ : Measure X) ν univ) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro r
  apply isSeqClosed_iff_isClosed.mp
  intro μs μ hs hw
  change -cellAffinityReal β (μ : Measure X) ν univ ≤ r
  by_contra! hn
  have hb : cellAffinityReal β (μ : Measure X) ν univ < -r := by linarith
  obtain ⟨n,hn⟩ := (compact_powerAffinity_eventually_lt_general hβ hβ' μ μs ν hw (-r) hb).exists
  have contra : -cellAffinityReal β (μs n : Measure X) ν univ ≤ r := hs n
  linarith

theorem confined_powerEntropy_lowerSemicontinuous {q : ℕ} {β : ℝ}
    (hβ : 0 < β) (hβ' : β < 1) {K : Set (Coord q)} (hK : IsCompact K) :
    LowerSemicontinuous (fun μ : ProbabilityMeasure K ↦
      powerEntropy β ((μ : Measure K).map Subtype.val)) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : K → Coord q := Subtype.val
  let ν : Measure K := (volume : Measure (Coord q)).comap f
  have em : MeasurableEmbedding f := .subtype_coe hK.measurableSet
  have r : range f = K := Subtype.range_coe
  haveI : IsFiniteMeasure ν := ⟨by
    change ((volume : Measure (Coord q)).comap f) univ < ⊤
    rw [em.comap_apply,image_univ,r]
    exact hK.measure_lt_top⟩
  have ref : ν.map f = (volume : Measure (Coord q)).restrict K := by
    rw [show ν = _ from rfl,em.map_comap,r]
  have eq (μ : ProbabilityMeasure K) :
      -cellAffinityReal β (μ : Measure K) ν univ = powerEntropy β ((μ : Measure K).map f) := by
    have supp : ((μ : Measure K).map f) Kᶜ = 0 := by
      rw [em.map_apply,show f ⁻¹' Kᶜ = ∅ by ext x; simp [f,x.property],measure_empty]
    letI : IsProbabilityMeasure ((μ : Measure K).map f) := (μ.map em.measurable.aemeasurable).property
    rw [← cellAffinity_map_embedding em,ref,← negative_powerEntropy_on_compact_reference hβ hβ' _ hK supp,neg_neg]
  simpa only [eq] using compact_negative_power_affinity_lowerSemicontinuous hβ hβ' ν

#print axioms compact_powerAffinity_eventually_lt_general
#print axioms compact_negative_power_affinity_lowerSemicontinuous
#print axioms confined_powerEntropy_lowerSemicontinuous
end
end WassersteinHarmonicMapUniqueness
