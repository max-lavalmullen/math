import MathProofs.SequentialConditionalErrorTail

/-! Reflection removes the one-state qualification in the checked
conditional prediction bound, and oracle regret is no larger. -/
open scoped BigOperators
open Finset Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem countLikelihood_reflect {x : ℝ} {t k : ℕ} (hk : k ≤ t) (b : Bool) :
    countLikelihood x t (t-k) b = countLikelihood x t k (!b) := by
  cases b <;> simp only [countLikelihood, Bool.false_eq_true, Bool.not_false, Bool.not_true,
    ↓reduceIte, Nat.choose_symm hk, Nat.sub_sub_self hk] <;> ring

theorem finiteBayes_reflect (ν : Measure ℝ) {t k : ℕ} (hk : k ≤ t) :
    finiteBayes ν t (t-k) = -finiteBayes ν t k := by
  have hp (x : ℝ) : countProbability x t (t-k) = countProbability x t k := by
    rw [countProbability,countLikelihood_reflect hk,countLikelihood_reflect hk,countProbability]
    simp only [Bool.not_true,Bool.not_false]
    ring
  have ho (x : ℝ) : countOracle x t (t-k) = -countOracle x t k := by
    rw [countOracle,countLikelihood_reflect hk,countLikelihood_reflect hk,countOracle]
    simp only [Bool.not_true,Bool.not_false]
    rw [add_comm (countLikelihood x t k false),←neg_div]
    congr 1
    ring
  simp_rw [finiteBayes,hp,ho,mul_neg,integral_neg,neg_div]

private theorem count_regret_le_state_error {x : ℝ} (hx : x ∈ Set.Icc 0 1) (t k : ℕ) (d : ℝ) :
    countProbability x t k * (countOracle x t k-d)^2 ≤
    (countLikelihood x t k true*(1/2-d)^2 + countLikelihood x t k false*(-1/2-d)^2)/2 := by
  let P := countLikelihood x t k true
  let M := countLikelihood x t k false
  have hp : 0 ≤ P := countLikelihood_nonneg hx _ _ _
  have hm : 0 ≤ M := countLikelihood_nonneg hx _ _ _
  change (P+M)/2*((P-M)/(2*(P+M))-d)^2 ≤ _
  change _ ≤ (P*(1/2-d)^2 + M*(-1/2-d)^2)/2
  by_cases hh : P+M = 0
  · have hP : P = 0 := by linarith
    have hM : M = 0 := by linarith
    simp [hP,hM]
  · rw [←sub_nonneg]
    convert div_nonneg (mul_nonneg hp hm) (by positivity : 0 ≤ 2*(P+M)) using 1
    field_simp [hh]
    ring

theorem terminalCountRisk_large_strength_bound {T t : ℕ} (hT : 0 < T) (ht : 0 < t)
    {a ℓ L δ η : ℝ} (ha : 0 ≤ a) (haU : a ≤ Real.sqrt (T:ℝ)) (hℓ : 0 ≤ ℓ) (hη : 0 < η)
    (hTt : t ≤ T) (hTL : 2*L^2 ≤ (T:ℝ)) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ timeRatio T t)
    (ν : ProbabilityMeasure (StrengthInterval (Real.sqrt (T:ℝ))))
    (hm : η ≤ (ν : Measure _).real (scaledStrengthBand (Real.sqrt (T:ℝ)) ℓ L))
    (d : ℕ → ℝ) (hd : ∀ k ≤ t, d k ∈ Set.Icc (-(1:ℝ)/2) (1/2))
    (he : ∀ k ≤ t, d k = finiteBayes (Measure.map
      (fun a : StrengthInterval (Real.sqrt (T:ℝ)) ↦ localAccuracy T a) (ν : Measure _)) t k) :
    terminalCountRisk t (localAccuracy T a) d ≤
      Real.exp (-(a^2*timeRatio T t)/8) + (η⁻¹*Real.exp (L^2-ℓ*a*δ/2))^2 := by
  have hR : (0:ℝ) < T := by exact_mod_cast hT
  have hx : localAccuracy T a ∈ Set.Icc 0 1 := ⟨div_nonneg ha (Real.sqrt_nonneg _),
    (div_le_one (Real.sqrt_pos.2 hR)).2 haU⟩
  let u (k : ℕ) := countLikelihood (localAccuracy T a) t k true*(1/2-d k)^2
  let v (k : ℕ) := countLikelihood (localAccuracy T a) t k false*(-1/2-d k)^2
  have huv : (∑ k ∈ range (t+1), v k) = ∑ k ∈ range (t+1), u k := by
    rw [← sum_range_reflect v]
    apply sum_congr rfl
    intro k hk
    have hK := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hd' : d (t-k) = -d k := by
      rw [he (t-k) (Nat.sub_le _ _),he k hK,finiteBayes_reflect _ hK]
    dsimp [u,v]
    rw [countLikelihood_reflect hK,Bool.not_false,hd']
    ring
  calc
    _ ≤ ∑ k ∈ range (t+1), (u k+v k)/2 := by
      unfold terminalCountRisk
      exact sum_le_sum fun k _ ↦ count_regret_le_state_error hx t k (d k)
    _ = ∑ k ∈ range (t+1), u k := by rw [←sum_div,sum_add_distrib,huv]; ring
    _ ≤ _ := positiveState_count_error_tail hT ht ha haU hℓ hη hTt hTL hδ₀ hδ ν hm d hd he

#print axioms terminalCountRisk_large_strength_bound
end
end MathProofs.SequentialRobustLearning
