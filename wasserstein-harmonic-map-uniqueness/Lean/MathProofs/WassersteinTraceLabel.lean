import MathProofs.WassersteinEuclideanStrongTrace

/-! The real Radon–Nikodym label on an equal mixture, and the exact
test-set variation identity that completes the manuscript's trace limit. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X : Type*} [MeasurableSpace X]

def halfLaw (ν : Measure X) : Measure X := (1 / 2 : ℝ≥0∞) • ν

def equalMixture (ν₁ ν₂ : Measure X) : Measure X := halfLaw ν₁ + halfLaw ν₂

def mixtureLabel (ν₁ ν₂ : Measure X) (x : X) : ℝ :=
  ((halfLaw ν₁).rnDeriv (equalMixture ν₁ ν₂) x).toReal

instance isFiniteMeasure_halfLaw (ν : Measure X) [IsFiniteMeasure ν] :
    IsFiniteMeasure (halfLaw ν) := by
  unfold halfLaw
  refine ⟨?_⟩
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)

instance isFiniteMeasure_equalMixture (ν₁ ν₂ : Measure X) [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] : IsFiniteMeasure (equalMixture ν₁ ν₂) := by
  unfold equalMixture
  infer_instance

theorem halfLaw_real (ν : Measure X) (A : Set X) :
    (halfLaw ν).real A = ν.real A / 2 := by
  rw [measureReal_def, halfLaw, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul]
  rw [ENNReal.toReal_div, ENNReal.toReal_one]
  norm_num [measureReal_def, div_eq_mul_inv, mul_comm]

theorem equalMixture_real (ν₁ ν₂ : Measure X) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (A : Set X) : (equalMixture ν₁ ν₂).real A = (ν₁.real A + ν₂.real A) / 2 := by
  unfold equalMixture
  rw [measureReal_def, Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _)
    (measure_ne_top _ _), ← measureReal_def, ← measureReal_def, halfLaw_real, halfLaw_real]
  ring

instance isProbabilityMeasure_equalMixture (ν₁ ν₂ : Measure X) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] : IsProbabilityMeasure (equalMixture ν₁ ν₂) := by
  refine ⟨?_⟩
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
  rw [← measureReal_def, equalMixture_real, ENNReal.toReal_one]
  norm_num

theorem halfLaw_le_mixture (ν₁ ν₂ : Measure X) :
    halfLaw ν₁ ≤ equalMixture ν₁ ν₂ := by
  intro A
  simp [equalMixture]

theorem measurable_mixtureLabel (ν₁ ν₂ : Measure X) : Measurable (mixtureLabel ν₁ ν₂) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem mixtureLabel_bounds (ν₁ ν₂ : Measure X) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    ∀ᵐ x ∂equalMixture ν₁ ν₂, mixtureLabel ν₁ ν₂ x ∈ Icc 0 1 := by
  filter_upwards [Measure.rnDeriv_le_one_of_le (halfLaw_le_mixture ν₁ ν₂)] with x hx
  exact ⟨ENNReal.toReal_nonneg, by
    simpa [mixtureLabel] using ENNReal.toReal_mono ENNReal.one_ne_top hx⟩

theorem mixtureLabel_integrable (ν₁ ν₂ : Measure X) [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] : Integrable (mixtureLabel ν₁ ν₂) (equalMixture ν₁ ν₂) := by
  simpa [mixtureLabel] using
    (Measure.integrableOn_toReal_rnDeriv (μ := halfLaw ν₁) (ν := equalMixture ν₁ ν₂)
      (s := univ) (measure_ne_top _ _))

theorem mixtureLabel_setIntegral (ν₁ ν₂ : Measure X) [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] (A : Set X) :
    (∫ x in A, mixtureLabel ν₁ ν₂ x ∂equalMixture ν₁ ν₂) = ν₁.real A / 2 := by
  unfold mixtureLabel
  rw [Measure.setIntegral_toReal_rnDeriv
    (Measure.absolutelyContinuous_of_le (halfLaw_le_mixture ν₁ ν₂)), halfLaw_real]

theorem mixtureLabel_l1_eq_test (ν₁ ν₂ : Measure X) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] :
    ∃ A : Set X, MeasurableSet A ∧
      (∫ x, |mixtureLabel ν₁ ν₂ x - 1 / 2| ∂equalMixture ν₁ ν₂) =
        (ν₁.real A - ν₂.real A) / 2 := by
  let σ := equalMixture ν₁ ν₂
  let h := mixtureLabel ν₁ ν₂
  let u : X → ℝ := fun x ↦ h x - 1/2
  let A : Set X := {x | 1 / 2 ≤ h x}
  have hA : MeasurableSet A := measurableSet_le measurable_const (measurable_mixtureLabel ν₁ ν₂)
  have hi : Integrable u σ := (mixtureLabel_integrable ν₁ ν₂).sub (integrable_const _)
  have hs : ∀ B, (∫ x in B, u x ∂σ) = ν₁.real B / 2 - σ.real B / 2 := by
    intro B
    dsimp [u, h, σ]
    rw [integral_sub (mixtureLabel_integrable ν₁ ν₂).integrableOn
      (integrable_const _), mixtureLabel_setIntegral, setIntegral_const, smul_eq_mul]
    ring
  have hu : (∫ x, u x ∂σ) = 0 := by
    rw [← setIntegral_univ, hs]
    norm_num
  have hsplit := integral_add_compl hA hi
  have hsplitAbs := integral_add_compl hA hi.abs
  have habA : (∫ x in A, |u x| ∂σ) = ∫ x in A, u x ∂σ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hA] with x hx
    exact abs_of_nonneg (sub_nonneg.mpr hx)
  have habAc : (∫ x in Aᶜ, |u x| ∂σ) = -(∫ x in Aᶜ, u x ∂σ) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hA.compl] with x hx
    exact abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hx))
  refine ⟨A,hA,?_⟩
  change (∫ x, |u x| ∂σ) = _
  rw [hu] at hsplit
  rw [← hsplitAbs,habA,habAc]
  have hval := hs A
  rw [show σ = equalMixture ν₁ ν₂ from rfl, equalMixture_real] at hval
  linarith

theorem centered_mixtureLabel_moment_le (ν₁ ν₂ : Measure X)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    ∃ A : Set X, MeasurableSet A ∧
      (∫ x, (mixtureLabel ν₁ ν₂ x - 1 / 2)^2 ∂equalMixture ν₁ ν₂) ≤
        (ν₁.real A - ν₂.real A) / 4 := by
  let σ := equalMixture ν₁ ν₂
  let h := mixtureLabel ν₁ ν₂
  let u : X → ℝ := fun x ↦ h x - 1 / 2
  have hi : Integrable u σ := (mixtureLabel_integrable ν₁ ν₂).sub (integrable_const _)
  have hM : Measurable u := (measurable_mixtureLabel ν₁ ν₂).sub_const _
  have hb : ∀ᵐ x ∂σ, u x ^ 2 ≤ (1 / 2) * |u x| := by
    filter_upwards [mixtureLabel_bounds ν₁ ν₂] with x hx
    have H : |u x| ≤ 1 / 2 := abs_le.mpr ⟨by
      have h₀ : 0 ≤ h x := hx.1
      dsimp [u]; linarith, by
      have h₁ : h x ≤ 1 := hx.2
      dsimp [u]; linarith⟩
    nlinarith [mul_nonneg (abs_nonneg (u x)) (sub_nonneg.mpr H), sq_abs (u x)]
  have hdom : Integrable (fun x ↦ (1 / 2) * |u x|) σ := hi.abs.const_mul _
  have hsq : Integrable (fun x ↦ u x ^ 2) σ := by
    refine hdom.mono' (hM.pow_const _).aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (u x))] using hx
  obtain ⟨A,hA,hL⟩ := mixtureLabel_l1_eq_test ν₁ ν₂
  refine ⟨A,hA,?_⟩
  have H := integral_mono_ae hsq hdom hb
  rw [integral_const_mul] at H
  change (∫ x, |u x| ∂σ) = _ at hL
  rw [hL] at H
  show (∫ x, u x ^ 2 ∂σ) ≤ _
  linarith

/-- The common absolutely continuous trace forces the interior squared-label
defect to vanish along any sequence satisfying the two entropy bounds. -/
theorem centered_mixtureLabel_tendsto_zero {q : ℕ} {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (μ : ProbabilityMeasure (Coord q)) (a b : ℕ → ProbabilityMeasure (Coord q))
    {C : Set (Coord q)} (hc : IsCompact C) (hμ : (μ : Measure (Coord q)) Cᶜ = 0)
    (ha : ∀ n, (a n : Measure (Coord q)) Cᶜ = 0)
    (hb : ∀ n, (b n : Measure (Coord q)) Cᶜ = 0)
    (hac : (μ : Measure (Coord q)) ≪ volume)
    (hwa : Tendsto a atTop (𝓝 μ)) (hwb : Tendsto b atTop (𝓝 μ))
    (hea : Tendsto (fun n ↦ powerEntropy β (a n : Measure (Coord q))) atTop
      (𝓝 (powerEntropy β (μ : Measure (Coord q)))))
    (heb : Tendsto (fun n ↦ powerEntropy β (b n : Measure (Coord q))) atTop
      (𝓝 (powerEntropy β (μ : Measure (Coord q))))) :
    Tendsto (fun n ↦ ∫ x, (mixtureLabel (a n : Measure (Coord q))
      (b n : Measure (Coord q)) x - 1 / 2)^2 ∂equalMixture (a n : Measure (Coord q))
        (b n : Measure (Coord q))) atTop (𝓝 0) := by
  have hTa := euclidean_strong_trace hβ hβ' μ a hc hμ ha hac hwa hea
  have hTb := euclidean_strong_trace hβ hβ' μ b hc hμ hb hac hwb heb
  rw [tendsto_order]
  constructor
  · intro l hl
    exact Eventually.of_forall fun n ↦ hl.trans_le (integral_nonneg fun _ ↦ sq_nonneg _)
  · intro ε hε
    filter_upwards [hTa ε hε,hTb ε hε] with n hna hnb
    obtain ⟨A,hA,hest⟩ := centered_mixtureLabel_moment_le
      (a n : Measure (Coord q)) (b n : Measure (Coord q))
    have haA := (abs_lt.mp (hna A hA)).2
    have hbA := (abs_lt.mp (hnb A hA)).1
    linarith

theorem mixtureLabel_square_integrable (ν₁ ν₂ : Measure X) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] :
    Integrable (fun x ↦ mixtureLabel ν₁ ν₂ x ^ 2) (equalMixture ν₁ ν₂) := by
  refine (integrable_const (1 : ℝ)).mono' ((measurable_mixtureLabel ν₁ ν₂).pow_const _).aestronglyMeasurable ?_
  filter_upwards [mixtureLabel_bounds ν₁ ν₂] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2),hx.2]

theorem mixtureLabel_mean (ν₁ ν₂ : Measure X) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] :
    (∫ x, mixtureLabel ν₁ ν₂ x ∂equalMixture ν₁ ν₂) = 1 / 2 := by
  rw [← setIntegral_univ, mixtureLabel_setIntegral, measureReal_univ_eq_one]

theorem mixtureLabel_centered_eq_second (ν₁ ν₂ : Measure X) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] :
    (∫ x, (mixtureLabel ν₁ ν₂ x - 1 / 2)^2 ∂equalMixture ν₁ ν₂) =
      (∫ x, mixtureLabel ν₁ ν₂ x ^ 2 ∂equalMixture ν₁ ν₂) - 1 / 4 :=
  label_centered_second_moment _ (mixtureLabel_integrable ν₁ ν₂)
    (mixtureLabel_square_integrable ν₁ ν₂) (mixtureLabel_mean ν₁ ν₂)

/-- The centered defect vanishes for precisely the pairs of equal laws. -/
theorem eq_of_mixtureLabel_centered_zero (ν₁ ν₂ : Measure X) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂]
    (hh : (∫ x, (mixtureLabel ν₁ ν₂ x - 1 / 2)^2 ∂equalMixture ν₁ ν₂) = 0) :
    ν₁ = ν₂ := by
  let σ := equalMixture ν₁ ν₂
  have hM : σ = (ENNReal.ofReal (1/2 : ℝ)) • (ν₁ + ν₂) := by
    rw [show ENNReal.ofReal (1/2 : ℝ) = (1 / 2 : ℝ≥0∞) by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]; norm_num,
      smul_add]
    rfl
  have hL : σ.withDensity (fun x ↦ ENNReal.ofReal (mixtureLabel ν₁ ν₂ x)) =
      ENNReal.ofReal (1/2 : ℝ) • ν₁ := by
    rw [show ENNReal.ofReal (1/2 : ℝ) = (1 / 2 : ℝ≥0∞) by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]; norm_num,
      ← show halfLaw ν₁ = (1 / 2 : ℝ≥0∞) • ν₁ from rfl,
      ← Measure.withDensity_rnDeriv_eq _ _
        (Measure.absolutelyContinuous_of_le (halfLaw_le_mixture ν₁ ν₂))]
    apply withDensity_congr_ae
    filter_upwards [Measure.rnDeriv_ne_top (halfLaw ν₁) σ] with x hx
    exact ENNReal.ofReal_toReal hx
  apply equal_laws_of_label_second σ ν₁ ν₂ hM hL (mixtureLabel_integrable ν₁ ν₂)
    (mixtureLabel_square_integrable ν₁ ν₂) (mixtureLabel_mean ν₁ ν₂)
  rw [mixtureLabel_centered_eq_second] at hh
  linarith

/-- Once renormalization has made the second moment constant in the source,
a common regular trace identifies that constant and proves equality.
The analytic construction of such a boundary sequence is not assumed here
to follow from minimality. -/
theorem boundary_trace_forces_equal_constant_moment {q : ℕ} {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (μ : ProbabilityMeasure (Coord q)) (a b : ℕ → ProbabilityMeasure (Coord q))
    {C : Set (Coord q)} (hc : IsCompact C) (hμ : (μ : Measure (Coord q)) Cᶜ = 0)
    (ha : ∀ n, (a n : Measure (Coord q)) Cᶜ = 0)
    (hb : ∀ n, (b n : Measure (Coord q)) Cᶜ = 0)
    (hac : (μ : Measure (Coord q)) ≪ volume)
    (hwa : Tendsto a atTop (𝓝 μ)) (hwb : Tendsto b atTop (𝓝 μ))
    (hea : Tendsto (fun n ↦ powerEntropy β (a n : Measure (Coord q))) atTop
      (𝓝 (powerEntropy β (μ : Measure (Coord q)))))
    (heb : Tendsto (fun n ↦ powerEntropy β (b n : Measure (Coord q))) atTop
      (𝓝 (powerEntropy β (μ : Measure (Coord q)))))
    (c : ℝ) (hconst : ∀ n, (∫ x, mixtureLabel (a n : Measure (Coord q))
      (b n : Measure (Coord q)) x ^ 2 ∂equalMixture (a n : Measure (Coord q))
        (b n : Measure (Coord q))) = c) :
    c = 1/4 ∧ ∀ n, a n = b n := by
  have hT := centered_mixtureLabel_tendsto_zero hβ hβ' μ a b hc hμ ha hb hac hwa hwb hea heb
  simp_rw [mixtureLabel_centered_eq_second, hconst] at hT
  have hz : c - 1 / 4 = 0 := tendsto_nhds_unique tendsto_const_nhds hT
  refine ⟨by linarith, fun n ↦ ?_⟩
  apply Subtype.ext
  exact eq_of_mixtureLabel_centered_zero (a n : Measure (Coord q)) (b n : Measure (Coord q)) (by
    rw [mixtureLabel_centered_eq_second, hconst n, hz])

#print axioms boundary_trace_forces_equal_constant_moment
#print axioms eq_of_mixtureLabel_centered_zero
#print axioms centered_mixtureLabel_tendsto_zero
#print axioms mixtureLabel_l1_eq_test
end
end WassersteinHarmonicMapUniqueness
