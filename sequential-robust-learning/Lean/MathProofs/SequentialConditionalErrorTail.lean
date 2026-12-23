import MathProofs.SequentialActualPriorTail
import MathProofs.SequentialBiasedHoeffding

/-! Uniform reduction of the conditional positive-state squared prediction error
to the bad count tail and the band-mass posterior bound. -/
open scoped BigOperators
open Finset Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem positiveState_count_error_tail {T t : ℕ} (hT : 0 < T) (ht : 0 < t)
    {a ℓ L δ η : ℝ} (ha : 0 ≤ a) (haU : a ≤ Real.sqrt (T:ℝ)) (hℓ : 0 ≤ ℓ) (hη : 0 < η)
    (hTt : t ≤ T) (hTL : 2*L^2 ≤ (T:ℝ)) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ timeRatio T t)
    (ν : ProbabilityMeasure (StrengthInterval (Real.sqrt (T:ℝ))))
    (hm : η ≤ (ν : Measure _).real (scaledStrengthBand (Real.sqrt (T:ℝ)) ℓ L))
    (d : ℕ → ℝ) (hd : ∀ k ≤ t, d k ∈ Set.Icc (-(1:ℝ)/2) (1/2))
    (he : ∀ k ≤ t, d k = finiteBayes (Measure.map
      (fun a : StrengthInterval (Real.sqrt (T:ℝ)) ↦ localAccuracy T a) (ν : Measure _)) t k) :
    ∑ k ∈ range (t+1), countLikelihood (localAccuracy T a) t k true * (1/2-d k)^2 ≤
      Real.exp (-(a^2*timeRatio T t)/8) +
        (η⁻¹*Real.exp (L^2-ℓ*a*δ/2))^2 := by
  have hR : (0:ℝ) < T := by exact_mod_cast hT
  have hx : localAccuracy T a ∈ Set.Icc 0 1 := ⟨div_nonneg ha (Real.sqrt_nonneg _),
    (div_le_one (Real.sqrt_pos.2 hR)).2 haU⟩
  have hX' : localAccuracy T a ∈ Set.Icc (-1) 1 := ⟨by linarith [hx.1],hx.2⟩
  let C := η⁻¹*Real.exp (L^2-ℓ*a*δ/2)
  let u := a*Real.sqrt (timeRatio T t)/2
  let B (k : ℕ) := normalizedCount t k ≤ u
  let w (k : ℕ) := countLikelihood (localAccuracy T a) t k true
  let G (k : ℕ) := w k*(1/2-d k)^2
  have hU : 0 ≤ u := by dsimp [u]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hw (k : ℕ) : 0 ≤ w k := countLikelihood_nonneg hx t k true
  have hsum : ∑ k ∈ range (t+1), w k ≤ 1 := by
    simpa [w] using countLikelihood_centered_mgf hX' ht 0
  have hsmall : ∑ k ∈ (range (t+1)).filter B, G k ≤ Real.exp (-(a^2*timeRatio T t)/8) := by
    refine le_trans (sum_le_sum (fun k hk ↦ ?_)) (local_conditional_count_halfMean_tail ht ha hx.2)
    have hK := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
    have hd' := hd k hK
    have hS : (1/2-d k)^2 ≤ (1:ℝ)^2 := by
      apply pow_le_pow_left₀ <;> linarith [hd'.1,hd'.2]
    simpa [G] using mul_le_mul_of_nonneg_left hS (hw k)
  have hgood : ∑ k ∈ (range (t+1)).filter (fun k ↦ ¬ B k), G k ≤ C^2 := by
    calc
      _ ≤ ∑ k ∈ (range (t+1)).filter (fun k ↦ ¬ B k), w k * C^2 := by
        apply sum_le_sum
        intro k hk
        have hK := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
        have hb : u ≤ normalizedCount t k := (lt_of_not_ge (mem_filter.mp hk).2).le
        have hz : 0 ≤ normalizedCount t k := hU.trans hb
        have H := finite_prior_forecast_tail hT ht hK hℓ hη hTt hTL hδ hz ν hm
        rw [←he k hK] at H
        have h1 : ℓ*Real.sqrt δ*normalizedCount t k ≥ ℓ*a*δ/2 := by
          have hS := Real.sqrt_le_sqrt hδ
          have hu' : a*Real.sqrt δ/2 ≤ u := by dsimp [u]; gcongr
          have HH := mul_le_mul_of_nonneg_left (hu'.trans hb)
            (mul_nonneg hℓ (Real.sqrt_nonneg δ))
          have hE : ℓ*Real.sqrt δ*(a*Real.sqrt δ/2) = ℓ*a*δ/2 := calc
            _ = ℓ*a*(Real.sqrt δ)^2/2 := by ring
            _ = _ := by rw [Real.sq_sqrt hδ₀]
          rwa [hE] at HH
        have hD : 1/2-d k ≤ C := H.trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (inv_nonneg.mpr hη.le))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [(hd k hK).2]) hD 2) (hw k)
      _ ≤ ∑ k ∈ range (t+1), w k * C^2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ ↦ mul_nonneg (hw k) (sq_nonneg _))
      _ ≤ _ := by
        rw [←sum_mul]
        simpa using mul_le_mul_of_nonneg_right hsum (sq_nonneg C)
  rw [← sum_filter_add_sum_filter_not (range (t+1)) B]
  exact add_le_add hsmall hgood

#print axioms positiveState_count_error_tail
end
end MathProofs.SequentialRobustLearning
