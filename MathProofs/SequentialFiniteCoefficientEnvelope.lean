import MathProofs.SequentialFiniteRiskThirdJet
import MathProofs.SequentialThirdCoefficientBounds

/-! A single explicit coefficient envelope over compact strength sets,
uniform in the horizon, date, and bounded forecast. -/
open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1100000

theorem finiteCoefficient_envelope {T t : ℕ} {a A : ℝ}
    (hT : 0 < T) (hTa : 2*A^2 ≤ (T:ℝ)) (ht : t ≤ T) (ha : a ∈ Icc 0 A) :
    let M := 64*(1+A)
    localLogBaseline T t a ≤ 0 ∧ |localLogTilt T t a| ≤ M ∧
      |α₁ T t a| ≤ M ∧ |α₂ T t a| ≤ M ∧ |α₃ T t a| ≤ M ∧
      |β₁ T t a| ≤ M ∧ |β₂ T t a| ≤ M ∧ |β₃ T t a| ≤ M := by
  let V := localVariance T a
  have hA : 0 ≤ A := ha.1.trans ha.2
  have hT1 : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0:ℝ) < T := (by norm_num : (0:ℝ) < 1).trans_le hT1
  have ht' : (t:ℝ) ≤ T := by exact_mod_cast ht
  have hTime : timeRatio T t ∈ Icc (0:ℝ) 1 := by
    unfold timeRatio
    exact ⟨div_nonneg (Nat.cast_nonneg _) hT0.le,(div_le_one hT0).2 ht'⟩
  have hSqrt : Real.sqrt (timeRatio T t) ≤ 1 :=
    (Real.sqrt_le_sqrt hTime.2).trans_eq Real.sqrt_one
  have hV : 1/2 ≤ V := (localVariance_at_least_half hT hTa ha).1
  have hVp : 0 < V := (by norm_num : (0:ℝ) < 1/2).trans_le hV
  have hV2 : (1/2:ℝ)^2 ≤ V^2 := pow_le_pow_left₀ (by norm_num) hV 2
  have hFr0 : 0 ≤ a^2/(T:ℝ) := div_nonneg (sq_nonneg _) hT0.le
  have hFr : a^2/(T:ℝ) ≤ 1/2 := by
    have h := pow_le_pow_left₀ ha.1 ha.2 2
    exact (div_le_iff₀ hT0).2 (by linarith only [h,hTa])
  have hα : localLogBaseline T t a ≤ 0 := by
    unfold localLogBaseline
    rw [←localVariance_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (Real.log_nonpos hVp.le (localVariance_at_least_half hT hTa ha).2.1)
  have hβ (x : ℝ) (hx : x ∈ Icc 0 A) : |β₁ T t x| ≤ 2 := by
    have h := (localVariance_at_least_half hT hTa hx).1
    have hp : 0 < localVariance T x := (by norm_num : (0:ℝ) < 1/2).trans_le h
    unfold β₁
    rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hp.le)]
    apply (div_le_iff₀ hp).2
    linarith only [h,hSqrt]
  have hβs : |localLogTilt T t a| ≤ 2*a := by
    have he : localLogTilt T t 0 = 0 := by simp [localLogTilt,localAccuracy]
    have htB := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := 0) (b := A) (f := localLogTilt T t) (f' := β₁ T t) (C := 2)
      (fun x hx ↦ (localLogTilt_deriv hT (localVariance_at_least_half hT hTa hx).2.2).hasDerivWithinAt)
      (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hβ x (Ico_subset_Icc_self hx)) a ha
    simpa only [he,sub_zero,Real.norm_eq_abs] using htB
  have hα₁ : |α₁ T t a| ≤ 2*A := by
    unfold α₁
    rw [neg_mul,neg_div,abs_neg,abs_of_nonneg (div_nonneg (mul_nonneg hTime.1 ha.1) hVp.le)]
    apply (div_le_iff₀ hVp).2
    have h := mul_le_mul hTime.2 ha.2 ha.1 zero_le_one
    have hh := mul_le_mul_of_nonneg_left hV (show 0 ≤ 2*A by positivity)
    linarith only [h,hh]
  have hα₂ : |α₂ T t a| ≤ 6 := by
    unfold α₂
    rw [neg_mul,neg_div,abs_neg,abs_of_nonneg
      (div_nonneg (mul_nonneg hTime.1 (by linarith only [hFr0])) (sq_nonneg _))]
    apply (div_le_iff₀ (pow_pos hVp 2)).2
    have h := mul_le_mul hTime.2 (show 1+a^2/(T:ℝ) ≤ 3/2 by linarith only [hFr])
      (show 0 ≤ 1+a^2/(T:ℝ) by linarith only [hFr0]) zero_le_one
    linarith only [h,hV2]
  have hβ₂ : |β₂ T t a| ≤ 8*A := by
    unfold β₂
    have hp : 0 ≤ 2*a/(T:ℝ) := div_nonneg (mul_nonneg (by norm_num) ha.1) hT0.le
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hp) (sq_nonneg _))]
    apply (div_le_iff₀ (pow_pos hVp 2)).2
    have hfrac : 2*a/(T:ℝ) ≤ 2*A :=
      (div_le_self (mul_nonneg (by norm_num) ha.1) hT1).trans (by linarith only [ha.2])
    have hN := mul_le_mul hSqrt hfrac hp zero_le_one
    have hh := mul_le_mul_of_nonneg_left hV2 (show 0 ≤ 8*A by positivity)
    linarith only [hN,hh]
  have h₃ := thirdCoeff_point_bounds hT hTa ht ha
  refine ⟨hα,hβs.trans ?_,hα₁.trans ?_,hα₂.trans ?_,h₃.1.trans ?_,
    (hβ a ha).trans ?_,hβ₂.trans ?_,h₃.2.trans ?_⟩ <;> linarith only [hA,ha.2]

#print axioms finiteCoefficient_envelope
end
end MathProofs.SequentialRobustLearning
