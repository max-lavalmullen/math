import MathProofs.SequentialThirdStrength

/-! Uniform bounds on the derivatives of both log coefficients for all
dates t ≤ T and all sufficiently large horizons on a fixed strength interval. -/
open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1100000

theorem localVariance_at_least_half {T : ℕ} {a A : ℝ} (hT : 0 < T)
    (hTa : 2*A^2 ≤ (T:ℝ)) (ha : a ∈ Icc 0 A) :
    1/2 ≤ localVariance T a ∧ localVariance T a ≤ 1 ∧ |localAccuracy T a| < 1 := by
  have tP : 0 < (T:ℝ) := by exact_mod_cast hT
  have hA2 : a^2 ≤ A^2 := pow_le_pow_left₀ ha.1 ha.2 2
  have hFrac : a^2/(T:ℝ) ≤ 1/2 :=
    (div_le_iff₀ tP).2 (by linarith only [hTa,hA2])
  have hp : 1/2 ≤ localVariance T a := by unfold localVariance; linarith only [hFrac]
  have hu : localVariance T a ≤ 1 := by
    unfold localVariance
    exact sub_le_self _ (div_nonneg (sq_nonneg _) tP.le)
  have hAcc : |localAccuracy T a| < 1 := by
    rw [localVariance_eq,←sq_abs] at hp
    by_contra! hn
    have hs : (1:ℝ) ≤ |localAccuracy T a|^2 := by
      calc
        _ = (1:ℝ)^2 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hn 2
    linarith only [hp,hs]
  exact ⟨hp,hu,hAcc⟩

private theorem sqrt_timeRatio_le_one {T t : ℕ} (ht : t ≤ T) :
    Real.sqrt (timeRatio T t) ≤ 1 := by
  unfold timeRatio
  have h : (t:ℝ) ≤ T := by exact_mod_cast ht
  exact (Real.sqrt_le_sqrt (div_le_one_of_le₀ h (Nat.cast_nonneg _))).trans_eq Real.sqrt_one

theorem thirdCoeff_point_bounds {T t : ℕ} {a A : ℝ}
    (hT : 0 < T) (hTa : 2*A^2 ≤ (T:ℝ)) (ht : t ≤ T)
    (ha : a ∈ Icc 0 A) :
    |(-timeRatio T t*(2*a/(T:ℝ))*(3+a^2/(T:ℝ))/(localVariance T a)^3)| ≤ 56*A ∧
      |(Real.sqrt (timeRatio T t)*(2/(T:ℝ))*(1+3*a^2/(T:ℝ))/(localVariance T a)^3)| ≤ 40 := by
  let V := localVariance T a
  have hV : 1/2 ≤ V := (localVariance_at_least_half hT hTa ha).1
  have hVpos : 0 < V := (by norm_num : (0:ℝ) < 1/2).trans_le hV
  have hV3 : (1/2:ℝ)^3 ≤ V^3 := pow_le_pow_left₀ (by norm_num) hV 3
  have hT1 : (1:ℝ) ≤ T := by exact_mod_cast hT
  have htR : (t:ℝ) ≤ T := by exact_mod_cast ht
  have hT0 : (0:ℝ) < T := (by norm_num : (0:ℝ) < 1).trans_le hT1
  have hA : 0 ≤ A := ha.1.trans ha.2
  have hF0 : 0 ≤ a^2/(T:ℝ) := div_nonneg (sq_nonneg _) hT0.le
  have hF : a^2/(T:ℝ) ≤ 1/2 := by
    have h := pow_le_pow_left₀ ha.1 ha.2 2
    exact (div_le_iff₀ hT0).2 (by linarith only [h,hTa])
  have hTime : timeRatio T t ∈ Icc (0:ℝ) 1 := by
    unfold timeRatio
    exact ⟨div_nonneg (Nat.cast_nonneg _) hT0.le,(div_le_one hT0).2 htR⟩
  have hn₁ : 2*a/(T:ℝ) ≤ 2*A := by
    apply (div_le_iff₀ hT0).2
    calc
      _ ≤ 2*A := by linarith only [ha.2]
      _ ≤ _ := le_mul_of_one_le_right (by linarith only [hA]) hT1
  have hn₂ : (2:ℝ)/(T:ℝ) ≤ 2 :=
    div_le_self (by norm_num) hT1
  have hpos₁ : 0 ≤ 2*a/(T:ℝ) := div_nonneg (mul_nonneg (by norm_num) ha.1) hT0.le
  have hpos₂ : 0 ≤ (2:ℝ)/(T:ℝ) := div_nonneg (by norm_num) hT0.le
  have h₁ : timeRatio T t*(2*a/(T:ℝ))*(3+a^2/(T:ℝ)) ≤ 7*A := by
    calc
      _ ≤ (1:ℝ)*(2*A)*(7/2) := by gcongr <;> linarith only [hTime.1,hTime.2,hF,hF0,hn₁,hpos₁]
      _ = _ := by ring
  have h₂ : Real.sqrt (timeRatio T t)*(2/(T:ℝ))*(1+3*a^2/(T:ℝ)) ≤ 5 := by
    rw [mul_div_assoc]
    calc
      _ ≤ (1:ℝ)*2*(5/2) := by gcongr <;> linarith only [sqrt_timeRatio_le_one ht,hF,hF0,hn₂,hpos₂]
      _ = _ := by norm_num
  constructor
  · change |-timeRatio T t*(2*a/(T:ℝ))*(3+a^2/(T:ℝ))/V^3| ≤ _
    rw [abs_div,abs_of_pos (pow_pos hVpos 3),neg_mul,neg_mul,abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg hTime.1 hpos₁) (by linarith only [hF0]))]
    apply (div_le_iff₀ (pow_pos hVpos 3)).2
    exact h₁.trans (by
      have hh := mul_le_mul_of_nonneg_left hV3 (show 0 ≤ 56*A by positivity)
      norm_num at hh ⊢
      linarith only [hh])
  · change |Real.sqrt (timeRatio T t)*(2/(T:ℝ))*(1+3*a^2/(T:ℝ))/V^3| ≤ _
    rw [abs_div,abs_of_pos (pow_pos hVpos 3),abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (pow_pos hVpos 3)).2
    exact h₂.trans (by nlinarith only [hV3])

#print axioms thirdCoeff_point_bounds
end
end MathProofs.SequentialRobustLearning
