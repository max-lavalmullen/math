import MathProofs.SequentialFiniteTimeTail

/-! Quantified exclusion of large-strength contacts for all sufficiently long
horizons with a fixed positive-strength prior band. -/
open scoped Topology
open Filter Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

private theorem finiteTail_vanishes {ℓ L δ η : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) :
    Tendsto (fun a : ℝ ↦ Real.exp (-(a^2*δ)/8) +
      (η⁻¹*Real.exp (L^2-ℓ*a*δ/2))^2) atTop (𝓝 0) := by
  have hA : Tendsto (fun a : ℝ ↦ -(a^2*δ)/8) atTop atBot := by
    have H := (tendsto_pow_atTop (α := ℝ) two_ne_zero).const_mul_atTop_of_neg
      (show -δ/8 < 0 by linarith)
    refine H.congr' (Eventually.of_forall fun a ↦ ?_)
    ring
  have hB : Tendsto (fun a : ℝ ↦ L^2-ℓ*a*δ/2) atTop atBot := by
    apply tendsto_atBot.mpr
    intro b
    have hc : 0 < ℓ*δ/2 := by positivity
    filter_upwards [eventually_ge_atTop ((L^2-b)/(ℓ*δ/2))] with a ha
    have H := (div_le_iff₀ hc).mp ha
    linarith only [H,show a*(ℓ*δ/2)=ℓ*a*δ/2 by ring]
  have H := (Real.tendsto_exp_atBot.comp hA).add
    (((Real.tendsto_exp_atBot.comp hB).const_mul η⁻¹).pow 2)
  simpa using H

theorem finiteRisk_contact_localization {ℓ L η v : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) (hv : 0 < v) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (T : ℕ), 0 < T → 2*L^2 ≤ (T:ℝ) →
    ∀ (ν : ProbabilityMeasure (StrengthInterval (Real.sqrt (T:ℝ)))),
      η ≤ (ν : Measure _).real (scaledStrengthBand (Real.sqrt (T:ℝ)) ℓ L) →
    ∀ (d : ℕ → ℕ → ℝ), CountForecastAdmissible d →
      (∀ t ∈ Finset.Icc 1 T, ∀ k ≤ t, d t k = finiteBayes (scaledFinitePrior T ν) t k) →
    ∀ a : ℝ, M ≤ a → a ≤ Real.sqrt (T:ℝ) → finiteRisk T (localAccuracy T a) d < v := by
  let δ : ℝ := min (v/2) (1/2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ' : δ < v := (min_le_left _ _).trans_lt (by linarith)
  have hδ'' : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have H := (finiteTail_vanishes (L := L) (η := η) hℓ hδ).eventually
    (p := fun x ↦ x < v-δ) (gt_mem_nhds (sub_pos.mpr hδ'))
  obtain ⟨M,hM⟩ := eventually_atTop.mp H
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  intro T hT hTL ν hm d hd he a hA hU
  have hpos : 0 ≤ a := (le_max_left 0 M).trans hA
  have hTail := hM a ((le_max_right 0 M).trans hA)
  have hRisk := finiteRisk_large_strength_bound hT hpos hU hℓ.le hη ⟨hδ.le,hδ''⟩ hTL ν hm d hd he
  linarith

#print axioms finiteRisk_contact_localization
end
end MathProofs.SequentialRobustLearning
