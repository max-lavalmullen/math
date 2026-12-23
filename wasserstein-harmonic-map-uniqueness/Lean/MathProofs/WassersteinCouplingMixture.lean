import MathProofs.WassersteinTraceLabel

/-! The original squared coupling energy is jointly convex under equal
mixtures. In particular, mixing maps preserves the common trace whenever
the component maps converge in the manuscript's squared distance. -/
open MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ}

theorem equalMixture_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ μ₂ : Measure X) {f : X → Y} (hf : Measurable f) :
    (equalMixture μ₁ μ₂).map f = equalMixture (μ₁.map f) (μ₂.map f) := by
  rw [equalMixture, Measure.map_add _ _ hf, equalMixture, halfLaw, halfLaw, halfLaw, halfLaw]
  simp only [Measure.map_smul]

theorem wassersteinSquared_equalMixture (α₁ α₂ β₁ β₂ : Measure (Coord q)) :
    wassersteinSquared (equalMixture α₁ α₂) (equalMixture β₁ β₂) ≤
      (1/2 : ℝ≥0∞) * wassersteinSquared α₁ β₁ + (1/2 : ℝ≥0∞) * wassersteinSquared α₂ β₂ := by
  let C (a b : Measure (Coord q)) :=
    {π : Measure (Coord q × Coord q) // π.map Prod.fst = a ∧ π.map Prod.snd = b}
  let f : Coord q × Coord q → ℝ≥0∞ :=
    fun yz ↦ ENNReal.ofReal (∑ j : Fin q, (yz.1 j-yz.2 j)^2)
  let cost (π : Measure (Coord q × Coord q)) := ∫⁻ yz, f yz ∂π
  have hh0 : (1/2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hhT : (1/2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  change wassersteinSquared (equalMixture α₁ α₂) (equalMixture β₁ β₂) ≤
    (1/2 : ℝ≥0∞) * (⨅ π : C α₁ β₁, cost π.1) + (1/2 : ℝ≥0∞) * (⨅ π : C α₂ β₂, cost π.1)
  simp only [ENNReal.mul_iInf_of_ne hh0 hhT]
  rw [ENNReal.iInf_add]
  apply le_iInf
  intro π₁
  rw [ENNReal.add_iInf]
  apply le_iInf
  intro π₂
  let π : C (equalMixture α₁ α₂) (equalMixture β₁ β₂) :=
    ⟨equalMixture π₁.1 π₂.1,by rw [equalMixture_map _ _ measurable_fst,π₁.2.1,π₂.2.1],
      by rw [equalMixture_map _ _ measurable_snd,π₁.2.2,π₂.2.2]⟩
  calc
    _ ≤ cost π.1 := iInf_le (fun x : C _ _ ↦ cost x.1) π
    _ = _ := by
      change cost (equalMixture π₁.1 π₂.1) = _
      unfold cost equalMixture halfLaw
      rw [lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure]
      rfl

theorem wassersteinSquared_equalMixture_right (α₁ α₂ β : Measure (Coord q))
    [IsProbabilityMeasure β] :
    wassersteinSquared (equalMixture α₁ α₂) β ≤
      (1/2 : ℝ≥0∞) * wassersteinSquared α₁ β + (1/2 : ℝ≥0∞) * wassersteinSquared α₂ β := by
  have h : equalMixture β β = β := by
    unfold equalMixture halfLaw
    rw [← add_smul,
      ENNReal.add_halves 1, one_smul]
  simpa only [h] using wassersteinSquared_equalMixture α₁ α₂ β β

theorem wassersteinSquared_equalMixture_common_trace {I : Type*} {F : Filter I}
    (a b : I → Measure (Coord q)) (g : Measure (Coord q)) [IsProbabilityMeasure g]
    (ha : Tendsto (fun i ↦ wassersteinSquared (a i) g) F (𝓝 0))
    (hb : Tendsto (fun i ↦ wassersteinSquared (b i) g) F (𝓝 0)) :
    Tendsto (fun i ↦ wassersteinSquared (equalMixture (a i) (b i)) g) F (𝓝 0) := by
  have hfin : (1/2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hA := ENNReal.Tendsto.const_mul ha (a := (1/2 : ℝ≥0∞)) (Or.inr hfin)
  have hB := ENNReal.Tendsto.const_mul hb (a := (1/2 : ℝ≥0∞)) (Or.inr hfin)
  have hU := hA.add hB
  simp only [mul_zero, add_zero] at hU
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU
    (fun i ↦ zero_le _) (fun i ↦ wassersteinSquared_equalMixture_right (a i) (b i) g)

#print axioms wassersteinSquared_equalMixture_common_trace
#print axioms wassersteinSquared_equalMixture_right
end
end WassersteinHarmonicMapUniqueness
