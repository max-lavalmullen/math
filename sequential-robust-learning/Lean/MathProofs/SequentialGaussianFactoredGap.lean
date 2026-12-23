import MathProofs.SequentialDyadicNearZero

/-! The two contact risks have a common positive kernel. Factoring before
evaluation avoids subtracting separately widened integrals. -/
open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1200000

theorem shifted_marginal_exp_factor (b u z : ℝ) :
    observationJet₀ u b z = phi z * Real.exp (-(b^2*u^2/2)) *
      ((1+(Real.exp (-(b*u*z)))^2)/Real.exp (-(b*u*z))) := by
  have hR : Real.exp (-(b*u*z)) ≠ 0 := Real.exp_ne_zero _
  have he (e : ℝ) :
      phi (z-e) = phi z * Real.exp (-(e^2/2))*Real.exp (e*z) := by
    unfold phi
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←Real.exp_add,←Real.exp_add]
    congr 2
    ring
  unfold observationJet₀ shiftedPhi
  rw [he,he]
  rw [show (u*b)^2 = b^2*u^2 by ring,show (-u*b)^2 = b^2*u^2 by ring,
    show (u*b)*z = b*u*z by ring,show (-u*b)*z = -(b*u*z) by ring]
  rw [show Real.exp (b*u*z) = (Real.exp (-(b*u*z)))⁻¹ by
    rw [Real.exp_neg,inv_inv]]
  field_simp [hR]
  ring

theorem gaussian_contactGap_kernel_factored {b w u z : ℝ}
    (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1) :
    let r := Real.exp (-(b*u*z))
    let k := (1-w)/w*Real.exp (b^2*u^2/2)
    realAppendixKernel 0 b b w u z - realAppendixKernel 0 0 b w u z =
      (u*phi z*(zeroRiskRatio r k)^2) * (2*((1-w)/w)*k*r/(1+r^2)-1) := by
  let r := Real.exp (-(b*u*z))
  let k := (1-w)/w*Real.exp (b^2*u^2/2)
  let q := Real.exp (-(b^2*u^2/2))
  have hR : 0 < r := Real.exp_pos _
  have hK : 0 ≤ k := mul_nonneg (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le) (Real.exp_nonneg _)
  have hP : q*k = (1-w)/w := by
    dsimp [q,k]
    rw [mul_left_comm,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  have hKden : 0 < 1+r^2+2*k*r := zeroRiskRatio_den_pos hR.le hK
  have hRden : 0 < 1+r^2 := by positivity
  have hD : saddleForecast b w (u^2) z = zeroRiskRatio r k/2 := by
    have h := saddleForecast_eq_exp_ratio b w u z hu hw
    have h' : 2*saddleForecast b w (u^2) z = zeroRiskRatio r k := h
    linarith only [h']
  have hO : oracleJet₀ (u*z) b = zeroRiskRatio r 0/2 := by
    unfold oracleJet₀
    rw [show u*z*b = b*u*z by ring,tanh_eq_zeroRiskRatio]
  have hM : observationJet₀ u b z = phi z * q*((1+r^2)/r) :=
    shifted_marginal_exp_factor b u z
  have h0 : realAppendixKernel 0 0 b w u z = u*phi z*(zeroRiskRatio r k)^2 :=
    realAppendixKernel_zero_ratio (b := b) (z := z) hu hw
  have h1 : realAppendixKernel 0 b b w u z =
      2*u*(observationJet₀ u b z*(oracleJet₀ (u*z) b-saddleForecast b w (u^2) z)^2) := by
    rfl
  change realAppendixKernel 0 b b w u z - realAppendixKernel 0 0 b w u z =
    (u*phi z*(zeroRiskRatio r k)^2) * (2*((1-w)/w)*k*r/(1+r^2)-1)
  rw [h1,h0,hM,hO,hD,←hP]
  simp only [zeroRiskRatio,mul_zero,zero_mul,add_zero]
  field_simp [hR.ne',hKden.ne',hRden.ne']
  ring

#print axioms gaussian_contactGap_kernel_factored
end
end MathProofs.SequentialRobustLearning
