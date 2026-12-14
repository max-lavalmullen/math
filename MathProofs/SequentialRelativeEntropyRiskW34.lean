import MathProofs.SequentialRelativeEntropyDivergenceW34

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 3500000

theorem observationJet_likelihood (a u z : ℝ) :
    observationJet₀ u a z=2*phi z*gapLikelihood a u z := by
  rw [shifted_marginal_exp_factor]
  unfold gapLikelihood
  rw [Real.cosh_eq]
  let r := Real.exp (-(a*u*z))
  have hr : r ≠ 0 := Real.exp_ne_zero _
  have H : Real.exp (a*u*z)=r⁻¹ := by simp [r,Real.exp_neg]
  rw [H]
  change phi z*Real.exp (-(a^2*u^2/2))*((1+r^2)/r) =
    2*phi z*(Real.exp (-(a^2*u^2/2))*((r⁻¹+r)/2))
  field_simp [hr] <;> ring

theorem oracleJet_likelihood (a u z : ℝ) :
    oracleJet₀ (u*z) a = gapLikelihoodOdd a u z/(2*gapLikelihood a u z) := by
  unfold oracleJet₀ gapLikelihoodOdd gapLikelihood
  rw [Real.tanh_eq_sinh_div_cosh, show u*z*a=a*u*z by ring]
  field_simp [(Real.cosh_pos (a*u*z)).ne', Real.exp_ne_zero (-(a^2*u^2/2))] <;> ring

theorem saddleForecast_riskMixRatio {b w u z : ℝ} (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1) :
    saddleForecast b w (u^2) z = riskMixRatio b w u z/2 := by
  have hM := (gapMix_pos hw (gapLikelihood_pos b u z)).ne'
  have hE : Real.exp (b^2*u^2/2) ≠ 0 := Real.exp_ne_zero _
  unfold saddleForecast riskMixRatio
  rw [Real.sqrt_sq hu]
  unfold gapLikelihoodOdd
  rw [Real.exp_neg]
  let T := Real.exp (b^2*u^2/2)
  let C := Real.cosh (b*u*z)
  let S := Real.sinh (b*u*z)
  have hEQ : gapMix w (gapLikelihood b u z)=1-w+w*(T⁻¹*C) := by
    simp only [gapMix,gapLikelihood,Real.exp_neg,T,C]
  have hDen := add_pos (Real.cosh_pos (b*u*z))
    (mul_pos (div_pos (sub_pos.mpr hw.2) hw.1) (Real.exp_pos (b^2*u^2/2)))
  change S/(2*(C+(1-w)/w*T))=w*(T⁻¹*S)/gapMix w (gapLikelihood b u z)/2
  rw [hEQ] at hM ⊢
  change 0<C+(1-w)/w*T at hDen
  field_simp [hE, hM, hDen.ne', hw.1.ne']
  ring

theorem realRiskKernel_likelihood {a b w u z : ℝ} (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1) :
    realAppendixKernel 0 a b w u z =
      u*phi z*gapLikelihood a u z *
        (gapLikelihoodOdd a u z/gapLikelihood a u z-riskMixRatio b w u z)^2 := by
  simp only [realAppendixKernel,Fin.val_zero,show (0:ℕ)<3 by decide,dite_true]
  have hP : (⟨0, by decide⟩ : Fin 3)=0 := rfl
  rw [hP]
  simp only [positiveLossJet,if_true]
  rw [lossJet₀, observationJet_likelihood,oracleJet_likelihood,saddleForecast_riskMixRatio hu hw]
  ring

def relRiskCorrection (a b w u z : ℝ) : ℝ :=
  let F := riskMixRatio b w u z
  u*phi z*(2*a*gapLikelihoodOdd a u z*F-(a+b)*gapLikelihood a u z*F^2)

/-- The error has exactly one off-diagonal factor; the residual has no
true-oracle denominator and is a polynomial in the fixed forecast ratio. -/
theorem risk_entropy_linear_residual {a b w u z : ℝ}
    (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1) :
    a^2*realAppendixKernel 0 a b w u z =
      relRiskEntropy_t a b w u z + relRiskFlux_z a b w u z -
      (a-b)*relRiskCorrection a b w u z := by
  rw [relative_entropy_drift_square hw, realRiskKernel_likelihood hu hw]
  unfold relRiskCorrection
  have hL := (gapLikelihood_pos a u z).ne'
  field_simp [hL]
  ring

#print axioms realRiskKernel_likelihood
#print axioms risk_entropy_linear_residual
end
end MathProofs.SequentialRobustLearning
