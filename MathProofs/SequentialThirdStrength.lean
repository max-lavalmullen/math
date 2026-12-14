import MathProofs.SequentialLocalCoefficientDerivatives

/-! Third strength derivatives of the finite-experiment log coefficients. -/
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 750000

theorem localLogBaseline_deriv3 {T t : ℕ} {a : ℝ} (ha : |localAccuracy T a| < 1) :
    HasDerivAt (fun b ↦ -timeRatio T t*(1+b^2/(T:ℝ))/(localVariance T b)^2)
      (-timeRatio T t*(2*a/(T:ℝ))*(3+a^2/(T:ℝ))/(localVariance T a)^3) a := by
  have hp := ((hasDerivAt_id a).pow 2 |>.div_const (T:ℝ)).const_add 1
  have hm := (localVariance_deriv T a).pow 2
  have H := (hp.const_mul (-timeRatio T t)).div hm (pow_ne_zero 2 (localVariance_pos ha).ne')
  convert H using 1
  simp only [id_eq,Pi.pow_apply,Nat.reduceSub,Nat.cast_ofNat]
  have hv := (localVariance_pos ha).ne'
  have he : 3 + a^2/(T:ℝ) = localVariance T a + 2*(1+a^2/(T:ℝ)) := by unfold localVariance; ring
  rw [he]
  by_cases hT : (T:ℝ) = 0
  · simp [hT]
  · field_simp [hv,hT]
    ring

theorem localLogTilt_deriv3 {T t : ℕ} {a : ℝ} (ha : |localAccuracy T a| < 1) :
    HasDerivAt (fun b ↦ Real.sqrt (timeRatio T t)*(2*b/(T:ℝ))/(localVariance T b)^2)
      (Real.sqrt (timeRatio T t)*(2/(T:ℝ))*(1+3*a^2/(T:ℝ))/(localVariance T a)^3) a := by
  have hp := (((hasDerivAt_id a).const_mul 2).div_const (T:ℝ)).const_mul (Real.sqrt (timeRatio T t))
  have hm := (localVariance_deriv T a).pow 2
  have H := hp.div hm (pow_ne_zero 2 (localVariance_pos ha).ne')
  convert H using 1
  simp only [id_eq,mul_one,Pi.pow_apply,Nat.reduceSub,Nat.cast_ofNat]
  have hv := (localVariance_pos ha).ne'
  have he : 1 + 3*a^2/(T:ℝ) = localVariance T a + 4*a^2/(T:ℝ) := by unfold localVariance; ring
  rw [he]
  by_cases hT : (T:ℝ) = 0
  · simp [hT]
  · field_simp [hv,hT]
    ring

#print axioms localLogBaseline_deriv3
#print axioms localLogTilt_deriv3
end
end MathProofs.SequentialRobustLearning
