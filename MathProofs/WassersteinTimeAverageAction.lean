import MathProofs.WassersteinDirectionalAverage

/-! Time regularization of a nonnegative action cannot cost more on a
segment than the original action on the expanded segment. The expansion
error vanishes without a uniform bound on the original action. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem time_average_action_le_expanded (η : Measure ℝ) [IsProbabilityMeasure η]
    {ε a b : ℝ} (hab : a ≤ b) (support : ∀ᵐ u ∂η, u ∈ Icc (-ε) ε)
    {f : ℝ → ℝ} (mf : Measurable f) (nf : ∀ t, 0 ≤ f t) (iF : Integrable f volume) :
    (∫ t in Ioc a b, ∫ u, f (t-u) ∂η) ≤ ∫ t in Ioc (a-ε) (b+ε), f t := by
  let ℓ : Measure ℝ := volume
  let J := Ioc a b
  let F (u : ℝ) (t : ℝ) := f (t-u)
  have mF : Measurable (Function.uncurry F) :=
    mf.comp (measurable_snd.sub measurable_fst)
  have iU (u : ℝ) : Integrable (F u) ℓ := by
    simpa only [F, sub_eq_add_neg] using
      ((measurePreserving_add_right ℓ (-u)).integrable_comp mf.aestronglyMeasurable).2 iF
  have intU (u : ℝ) : (∫ t, ‖F u t‖ ∂ℓ) = ∫ t, f t ∂ℓ := by
    simpa only [F, Real.norm_of_nonneg (nf _), sub_eq_add_neg] using
      integral_add_right_eq_self f (-u)
  have iP : Integrable (Function.uncurry F) (η.prod ℓ) := by
    apply (integrable_prod_iff mF.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ iU,?_⟩
    simp only [Function.uncurry_apply_pair,intU]
    exact integrable_const _
  have sub : η.prod (ℓ.restrict J) ≤ η.prod ℓ := by
    calc
      _ = (η.prod ℓ).restrict (univ ×ˢ J) := by
        simpa only [Measure.restrict_univ] using (Measure.prod_restrict (μ:=η) (ν:=ℓ) univ J)
      _ ≤ _ := restrict_le_self
  have ip : Integrable (Function.uncurry F) (η.prod (ℓ.restrict J)) := iP.mono_measure sub
  have Sw : (∫ t in J, ∫ u, F u t ∂η ∂ℓ) = ∫ u, ∫ t in J, F u t ∂ℓ ∂η :=
    (integral_integral_swap ip).symm
  change (∫ t in J, ∫ u, F u t ∂η) ≤ _
  rw [Sw]
  have I : Integrable (fun u ↦ ∫ t in J, F u t ∂ℓ) η := ip.integral_prod_left
  have H : ∀ᵐ u ∂η, (∫ t in J, F u t ∂ℓ) ≤ ∫ t in Ioc (a-ε) (b+ε), f t := by
    filter_upwards [support] with u hu
    have Jshift : (∫ t in J, F u t ∂ℓ) = ∫ t in Ioc (a-u) (b-u), f t := by
      rw [show (∫ t in J, F u t ∂ℓ) = (∫ t in a..b, f (t-u)) from
        (intervalIntegral.integral_of_le hab).symm,
        intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_of_le (sub_le_sub_right hab u)]
    rw [Jshift]
    refine setIntegral_mono_set iF.integrableOn (ae_of_all _ nf) (ae_of_all _ fun x hx ↦ ?_)
    exact ⟨lt_of_le_of_lt (sub_le_sub_left hu.2 a) hx.1,
      le_trans hx.2 (by linarith [hu.1])⟩
  calc
    _ ≤ ∫ _ : ℝ, (∫ t in Ioc (a-ε) (b+ε), f t) ∂η := integral_mono_ae I (integrable_const _) H
    _ = _ := by simp [measureReal_def]

theorem expanded_interval_action_tendsto {a b : ℝ} {f : ℝ → ℝ} (iF : Integrable f volume) :
    Tendsto (fun ε : ℝ ↦ ∫ t in Ioc (a-ε) (b+ε), f t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioc a b, f t)) := by
  let J (ε : ℝ) := Ioc (a-ε) (b+ε)
  let mJ (ε : ℝ) : MeasurableSet (J ε) := measurableSet_Ioc
  change Tendsto (fun ε : ℝ ↦ ∫ t in J ε, f t) (𝓝[>] 0) (𝓝 (∫ t in Ioc a b, f t))
  simp_rw [← integral_indicator (mJ _)]
  rw [← integral_indicator (measurableSet_Ioc : MeasurableSet (Ioc a b))]
  apply tendsto_integral_filter_of_dominated_convergence (fun t : ℝ ↦ ‖f t‖)
  · exact Eventually.of_forall (fun ε ↦ (iF.indicator (mJ ε)).aestronglyMeasurable)
  · filter_upwards with ε
    exact ae_of_all _ (fun t ↦ by by_cases h : t ∈ J ε <;> simp [h])
  · exact iF.norm
  · have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ a := by
      apply ae_iff.mpr
      simpa only [not_not] using (measure_singleton a : (volume : Measure ℝ) {a} = 0)
    filter_upwards [hne] with t ht
    apply tendsto_const_nhds.congr'
    by_cases ha : a < t
    · by_cases hb : t ≤ b
      · filter_upwards [(self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioi 0)] with ε hε
        have h0 : 0 < ε := hε
        have h₁ : t ∈ Ioc a b := ⟨ha,hb⟩
        have h₂ : t ∈ J ε := ⟨by linarith,by linarith⟩
        rw [indicator_of_mem h₁,indicator_of_mem h₂]
      · have p : 0 < t-b := sub_pos.mpr (lt_of_not_ge hb)
        have tp : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < t-b :=
          nhdsWithin_le_nhds (gt_mem_nhds p)
        filter_upwards [tp] with ε hε
        have h₁ : t ∉ Ioc a b := fun h ↦ hb h.2
        have h₂ : t ∉ J ε := fun h ↦ by have h' := h.2; linarith
        rw [indicator_of_notMem h₁,indicator_of_notMem h₂]
    · have ta : t < a := lt_of_le_of_ne (le_of_not_gt ha) ht
      have p : 0 < a-t := sub_pos.mpr ta
      have tp : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < a-t :=
        nhdsWithin_le_nhds (gt_mem_nhds p)
      filter_upwards [tp] with ε hε
      have h₁ : t ∉ Ioc a b := fun h ↦ ha h.1
      have h₂ : t ∉ J ε := fun h ↦ by have h' := h.1; linarith
      rw [indicator_of_notMem h₁,indicator_of_notMem h₂]

#print axioms time_average_action_le_expanded
#print axioms expanded_interval_action_tendsto
end
end WassersteinHarmonicMapUniqueness
