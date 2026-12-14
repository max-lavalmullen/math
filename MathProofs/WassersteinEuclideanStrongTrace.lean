import MathProofs.WassersteinTraceMeasureTransfer
import Mathlib.Topology.TietzeExtension

/-! The manuscript's strong trace lemma for laws supported on a common
compact Euclidean target, with its original ambient power entropy. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem euclidean_strong_trace {q : ℕ} {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (μ : ProbabilityMeasure (Coord q)) (μs : ℕ → ProbabilityMeasure (Coord q))
    {C : Set (Coord q)} (hc : IsCompact C)
    (hμ : (μ:Measure (Coord q)) Cᶜ = 0)
    (hμs : ∀ n, (μs n : Measure (Coord q)) Cᶜ = 0)
    (hac : (μ:Measure (Coord q)) ≪ volume)
    (hw : Tendsto μs atTop (𝓝 μ))
    (he : Tendsto (fun n ↦ powerEntropy β (μs n : Measure (Coord q))) atTop
      (𝓝 (powerEntropy β (μ:Measure (Coord q))))) :
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ A, MeasurableSet A →
      |(μs n : Measure (Coord q)).real A-(μ:Measure (Coord q)).real A| < ε := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let f : C → Coord q := Subtype.val
  have hC := hc.isClosed.measurableSet
  have hf : MeasurableEmbedding f := MeasurableEmbedding.subtype_coe hC
  have hR : range f = C := Subtype.range_coe
  let ν : Measure C := (volume : Measure (Coord q)).comap f
  haveI : IsFiniteMeasure ν := ⟨by
    change ((volume : Measure (Coord q)).comap f) univ < ⊤
    rw [hf.comap_apply,image_univ,hR]
    exact hc.measure_lt_top⟩
  have hν : ν.map f = (volume : Measure (Coord q)).restrict C := by
    rw [show ν = _ from rfl,hf.map_comap,hR]
  let lift (m : ProbabilityMeasure (Coord q)) (hm : (m:Measure (Coord q)) Cᶜ = 0) :
      ProbabilityMeasure C :=
    ⟨(m:Measure (Coord q)).comap f, hf.isProbabilityMeasure_comap (by
      rw [hR]; exact hm)⟩
  let m := lift μ hμ
  let ms (n : ℕ) := lift (μs n) (hμs n)
  have hmap (m : ProbabilityMeasure (Coord q)) (hm : (m:Measure (Coord q)) Cᶜ = 0) :
      ((lift m hm : ProbabilityMeasure C) : Measure C).map f = m := by
    change ((m:Measure (Coord q)).comap f).map f = m
    rw [hf.map_comap,hR,Measure.restrict_eq_self_of_ae_mem hm]
  have hmac : (m:Measure C) ≪ ν := by
    apply Measure.AbsolutelyContinuous.mk
    intro A hA hz
    change ((μ:Measure (Coord q)).comap f) A = 0
    change ((volume : Measure (Coord q)).comap f) A = 0 at hz
    rw [hf.comap_apply] at hz ⊢
    exact hac hz
  have hweak : Tendsto ms atTop (𝓝 m) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro G
    obtain ⟨H,_,hHG⟩ :=
      G.exists_extension_norm_eq_of_isClosedEmbedding hc.isClosed.isClosedEmbedding_subtypeVal
    have hI (m' : ProbabilityMeasure (Coord q)) (hm' : (m':Measure (Coord q)) Cᶜ = 0) :
        (∫ x, G x ∂((lift m' hm' : ProbabilityMeasure C) : Measure C)) =
        ∫ x, H x ∂(m':Measure (Coord q)) := by
      rw [← hmap m' hm', hf.integral_map]
      exact congrArg (fun u : C → ℝ ↦ ∫ x, u x ∂((lift m' hm' : ProbabilityMeasure C) : Measure C)) hHG.symm
    have hT := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw H
    simpa only [m,ms,hI] using hT
  have hV (m' : ProbabilityMeasure (Coord q)) (hm' : (m':Measure (Coord q)) Cᶜ = 0) :
      cellAffinityReal β ((lift m' hm' : ProbabilityMeasure C) : Measure C) ν univ =
        -powerEntropy β (m':Measure (Coord q)) := by
    rw [← cellAffinity_map_embedding hf, hmap m' hm',hν,
      negative_powerEntropy_on_compact_reference hβ hβ' _ hc hm']
  have hPow : Tendsto (fun n ↦ cellAffinityReal β (ms n : Measure C) ν univ) atTop
      (𝓝 (cellAffinityReal β (m:Measure C) ν univ)) := by
    simpa only [ms,m,hV] using he.neg
  intro ε hε
  filter_upwards [compact_strong_trace_from_power_affinity hβ hβ' m ms ν hweak hmac hPow ε hε] with n hn
  intro A hA
  have H := hn (f ⁻¹' A) (hf.measurable hA)
  have h' (m' : ProbabilityMeasure (Coord q)) (hm' : (m':Measure (Coord q)) Cᶜ = 0) :
      ((lift m' hm' : ProbabilityMeasure C) : Measure C).real (f ⁻¹' A) =
        (m':Measure (Coord q)).real A := by
    simp only [measureReal_def, ← hf.map_apply, hmap m' hm']
  simpa only [m, ms, h' μ hμ,h' (μs n) (hμs n)] using H

#print axioms euclidean_strong_trace

end
end WassersteinHarmonicMapUniqueness
