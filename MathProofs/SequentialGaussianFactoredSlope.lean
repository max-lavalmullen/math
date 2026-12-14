import MathProofs.SequentialGaussianFactoredGap
import MathProofs.SequentialGaussianFactoredGapTail

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 2000000

theorem shifted_marginal_first_factor (b u z : ℝ) :
    observationJet₁ u b z =
      observationJet₀ u b z * (u*z*zeroRiskRatio (Real.exp (-(b*u*z))) 0-b*u^2) := by
  let r := Real.exp (-(b*u*z))
  let q := Real.exp (-(b^2*u^2/2))
  have hr : 0 < r := Real.exp_pos _
  have hN : 0 < 1+r^2 := by positivity
  have hp (e : ℝ) : phi (z-e) = phi z * Real.exp (-(e^2/2))*Real.exp (e*z) := by
    unfold phi
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←Real.exp_add,←Real.exp_add]
    congr 2
    ring
  have h₁ : shiftedPhi u b z = phi z*q/r := by
    unfold shiftedPhi
    rw [hp,show (u*b)^2 = b^2*u^2 by ring,
      show Real.exp (u*b*z) = r⁻¹ by
        rw [show u*b*z = - (-(b*u*z)) by ring,Real.exp_neg]]
    rfl
  have h₂ : shiftedPhi (-u) b z = phi z*q*r := by
    unfold shiftedPhi
    rw [hp,show (-u*b)^2 = b^2*u^2 by ring,show (-u*b)*z = -(b*u*z) by ring]
  rw [shifted_marginal_exp_factor]
  unfold observationJet₁ shiftedPhi₁
  rw [h₁,h₂]
  change (u*(z-u*b))*(phi z*q/r) + ((-u)*(z-(-u)*b))*(phi z*q*r) =
    (phi z*q*((1+r^2)/r))*(u*z*zeroRiskRatio r 0-b*u^2)
  simp only [zeroRiskRatio,mul_zero,zero_mul,add_zero]
  field_simp [hr.ne',hN.ne']
  ring

theorem gaussian_contactSlope_kernel_factored {b w u z : ℝ}
    (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1) :
    let r := Real.exp (-(b*u*z))
    let ρ := (1-w)/w
    let k := ρ*Real.exp (b^2*u^2/2)
    let D := zeroRiskRatio r k
    let T := zeroRiskRatio r 0
    realAppendixKernel 1 b b w u z =
      2*u*phi z*ρ*D*((u*z*T-b*u^2)*D*k*r/(1+r^2)+4*u*z*r^2/(1+r^2)^2) := by
  let r := Real.exp (-(b*u*z))
  let ρ := (1-w)/w
  let k := ρ*Real.exp (b^2*u^2/2)
  let q := Real.exp (-(b^2*u^2/2))
  let D := zeroRiskRatio r k
  let T := zeroRiskRatio r 0
  let N := 1+r^2
  have hr : 0 < r := Real.exp_pos _
  have hk : 0 ≤ k := mul_nonneg (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le) (Real.exp_nonneg _)
  have hN : 0 < N := by dsimp [N]; positivity
  have hden : 0 < 1+r^2+2*k*r := zeroRiskRatio_den_pos hr.le hk
  have hρ : q*k = ρ := by
    dsimp only [q,k]
    rw [mul_left_comm,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  have hM : observationJet₀ u b z = phi z*q*(N/r) := shifted_marginal_exp_factor b u z
  have hM₁ : observationJet₁ u b z = observationJet₀ u b z * (u*z*T-b*u^2) :=
    shifted_marginal_first_factor b u z
  have hF : saddleForecast b w (u^2) z = D/2 := by
    have he : 2*saddleForecast b w (u^2) z = D := saddleForecast_eq_exp_ratio b w u z hu hw
    linarith
  have hO : oracleJet₀ (u*z) b = T/2 := by
    unfold oracleJet₀
    rw [show u*z*b=b*u*z by ring,tanh_eq_zeroRiskRatio]
  have hΔ : T/2-D/2 = D*k*r/N := by
    simp only [T,D,N,zeroRiskRatio,mul_zero,zero_mul,add_zero]
    field_simp [hN.ne',hden.ne']
    ring
  have hC : Real.cosh (u*z*b) = N/(2*r) := by
    rw [Real.cosh_eq,show u*z*b=b*u*z by ring]
    change (Real.exp (b*u*z)+r)/2 = N/(2*r)
    rw [show Real.exp (b*u*z) = r⁻¹ by dsimp [r]; rw [Real.exp_neg,inv_inv]]
    dsimp only [N]
    field_simp [hr.ne']
    ring
  have hV : oracleJet₁ (u*z) b = 2*u*z*r^2/N^2 := by
    rw [oracleJet₁,hC]
    field_simp [hr.ne',hN.ne']
    ring
  change 2*u*(observationJet₁ u b z*(oracleJet₀ (u*z) b-saddleForecast b w (u^2) z)^2+
       2*observationJet₀ u b z*(oracleJet₀ (u*z) b-saddleForecast b w (u^2) z)*oracleJet₁ (u*z) b) =
      2*u*phi z*ρ*D*((u*z*T-b*u^2)*D*k*r/N+4*u*z*r^2/N^2)
  rw [hM₁,hM,hO,hF,hΔ,hV,←hρ]
  field_simp [hr.ne',hN.ne']
  ring

#print axioms gaussian_contactSlope_kernel_factored
end
end MathProofs.SequentialRobustLearning

