import MathProofs.OrderValueRareCentralSaturation

namespace OrderValue
noncomputable section

/-- The only central equality tuple lies strictly inside the exact finite-spike neighborhood. -/
theorem rare_center_is_interior {a p b w f : ℝ}
    (pe : p=optQ) (ae : a=balancedMean optQ)
    (be : b=1-a/2) (we : w=b) (fe : f=p*a/2) :
    0<p ∧ p<1/3 ∧ 2/5<a ∧ 7/10<b ∧ b<1 ∧ 1+f<11/10 ∧ w<1 ∧ 6/5<a+b := by
  have qg : (1/5:ℝ)<optQ := by
    have h : Real.sqrt (102:ℝ)≤51/5 := by
      nlinarith only [sqrt102_sq, Real.sqrt_nonneg (102:ℝ),
        sq_nonneg (Real.sqrt (102:ℝ)-51/5)]
    unfold optQ
    linarith only [h]
  have pg : (1/5:ℝ)<p := by rw [pe]; exact qg
  have pl : p≤3/10 := by rw [pe]; exact optQ_range.2
  have alb : (1/2:ℝ)≤a := by
    rw [ae]
    exact (balancedMean_props optQ optQ_range.1 optQ_range.2).1
  have aub : a<3/5 := by
    rw [ae]
    unfold balancedMean
    apply (div_lt_iff₀ (show 0<3-optQ by linarith only [optQ_range.2])).mpr
    linarith only [qg]
  have fub : f≤9/100 := by
    have m := mul_le_mul pl aub.le (by linarith only [alb] : 0≤a) (by norm_num : (0:ℝ)≤3/10)
    rw [fe]
    nlinarith only [m]
  exact ⟨by linarith only [pg],by linarith only [pl],by linarith only [alb],
    by linarith only [be,aub],by linarith only [be,alb],by linarith only [fub],
    by linarith only [we,be,alb],by linarith only [be,alb]⟩

#print axioms rare_center_is_interior
end
end OrderValue
