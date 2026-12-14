import MathProofs.WassersteinCompactStrongTrace

/-! Exact reference-measure and measurable-embedding transfers for the
power affinity used by the strong trace lemma. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem cellAffinity_map_embedding {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : MeasurableEmbedding f) (β : ℝ)
    (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    cellAffinityReal β (μ.map f) (ν.map f) univ = cellAffinityReal β μ ν univ := by
  unfold cellAffinityReal cellAffinityMass
  simp only [Measure.restrict_univ]
  congr 1
  rw [hf.lintegral_map]
  apply lintegral_congr_ae
  filter_upwards [hf.rnDeriv_map μ ν] with x hx
  rw [hx]

theorem rnDeriv_reference_restrict {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [SigmaFinite μ] [SigmaFinite ν] {C : Set X} (hC : MeasurableSet C) :
    μ.rnDeriv ν =ᵐ[ν.restrict C] μ.rnDeriv (ν.restrict C) := by
  have H : ν.restrict C ⟂ₘ ν.restrict Cᶜ := by
    refine ⟨Cᶜ,hC.compl,?_,?_⟩
    · rw [Measure.restrict_apply hC.compl]
      simp
    · rw [Measure.restrict_apply hC.compl.compl]
      simp
  have he := Measure.rnDeriv_add_right_of_mutuallySingular (μ:=μ) H
  rw [Measure.restrict_add_restrict_compl hC] at he
  exact he

theorem negative_powerEntropy_on_compact_reference {q : ℕ} {β : ℝ}
    (hβ : 0 < β) (hβ' : β < 1) (μ : Measure (Coord q)) [IsFiniteMeasure μ]
    {C : Set (Coord q)} (hc : IsCompact C) (hμ : μ Cᶜ = 0) :
    -powerEntropy β μ = cellAffinityReal β μ (volume.restrict C) univ := by
  let ν : Measure (Coord q) := volume
  have hcM := hc.isClosed.measurableSet
  haveI : IsFiniteMeasure (ν.restrict C) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact hc.measure_lt_top⟩
  let r (y : Coord q) := ((μ.rnDeriv ν y).toReal)^β
  have hzero : μ.rnDeriv ν =ᵐ[ν.restrict Cᶜ] 0 := by
    apply (lintegral_eq_zero_iff (Measure.measurable_rnDeriv μ ν)).mp
    exact le_antisymm ((Measure.setLIntegral_rnDeriv_le Cᶜ).trans_eq hμ) bot_le
  have hcut : r =ᵐ[ν] C.indicator r := by
    apply ae_of_ae_restrict_of_ae_restrict_compl C
    · filter_upwards [ae_restrict_mem hcM] with y hy
      exact (indicator_of_mem hy _).symm
    · filter_upwards [ae_restrict_mem hcM.compl,hzero] with y hy hz
      have hn : y ∉ C := hy
      change μ.rnDeriv ν y = 0 at hz
      simp [r,hz,indicator_of_notMem hn,Real.zero_rpow hβ.ne']
  unfold powerEntropy
  rw [neg_neg, integral_congr_ae hcut, integral_indicator hcM]
  rw [cellAffinityReal_density_integral hβ hβ' μ (ν.restrict C) univ,setIntegral_univ]
  apply integral_congr_ae
  filter_upwards [rnDeriv_reference_restrict μ ν hcM] with y hy
  simp only [r,realDensity,hy]

#print axioms cellAffinity_map_embedding
#print axioms negative_powerEntropy_on_compact_reference

end
end WassersteinHarmonicMapUniqueness
