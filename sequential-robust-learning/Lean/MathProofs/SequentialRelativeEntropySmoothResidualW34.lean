import MathProofs.SequentialRelativeEntropyRiskW34

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 2500000

def riskMixPositive (b w u z : ℝ) : ℝ :=
  w*gapLikelihood b u z/gapMix w (gapLikelihood b u z)

theorem riskMixRatio_obs_deriv {b w u z : ℝ} (hw : w ∈ Ioo 0 1) :
    HasDerivAt (riskMixRatio b w u)
      (b*u*(riskMixPositive b w u z-(riskMixRatio b w u z)^2)) z := by
  have hS := gapLikelihoodOdd_obs_deriv b u z
  have hL := gapLikelihood_obs_deriv b u z
  have hM : HasDerivAt (fun t ↦ gapMix w (gapLikelihood b u t))
      (w*(b*u*gapLikelihoodOdd b u z)) z := by
    simpa [gapMix] using (hL.const_mul w).const_add (1-w)
  have hm := (gapMix_pos hw (gapLikelihood_pos b u z)).ne'
  convert (hS.const_mul w).div hM hm using 1
  simp only [riskMixPositive,riskMixRatio,Pi.div_apply]
  field_simp [hm]
  ring

def gainFlux (a b w u z : ℝ) : ℝ :=
  phi z*gapLikelihood a u z*riskMixRatio b w u z

def gainFlux_z (a b w u z : ℝ) : ℝ :=
  let L := gapLikelihood a u z
  let F := riskMixRatio b w u z
  let P := riskMixPositive b w u z
  phi z*(-z*L*F+a*u*gapLikelihoodOdd a u z*F+L*b*u*(P-F^2))

theorem gainFlux_obs_deriv {a b w u z : ℝ} (hw : w ∈ Ioo 0 1) :
    HasDerivAt (gainFlux a b w u) (gainFlux_z a b w u z) z := by
  have hL := gapLikelihood_obs_deriv a u z
  have hF := riskMixRatio_obs_deriv (b:=b) (u:=u) (z:=z) hw
  convert ((hasDerivAt_phi z).mul hL).mul hF using 1
  simp only [gainFlux_z, Pi.mul_apply]
  ring

def entropyLinearCoeff (a b w u z : ℝ) : ℝ :=
  let F := riskMixRatio b w u z
  let P := riskMixPositive b w u z
  phi z*gapLikelihood a u z*(2*z*F-2*b*u*P)

def entropyQuadraticCoeff (a b w u z : ℝ) : ℝ :=
  u*phi z*gapLikelihood a u z*(riskMixRatio b w u z)^2

theorem risk_correction_smooth_residual {a b w u z : ℝ} :
    relRiskCorrection a b w u z =
      2*gainFlux_z a b w u z + entropyLinearCoeff a b w u z -
      (a-b)*entropyQuadraticCoeff a b w u z := by
  unfold relRiskCorrection gainFlux_z entropyLinearCoeff entropyQuadraticCoeff
  ring

theorem risk_entropy_smooth_residual {a b w u z : ℝ} (hu : 0 ≤ u) (hw : w ∈ Ioo 0 1) :
    a^2*realAppendixKernel 0 a b w u z =
      relRiskEntropy_t a b w u z +
      (relRiskFlux_z a b w u z-2*(a-b)*gainFlux_z a b w u z) -
      (a-b)*entropyLinearCoeff a b w u z + (a-b)^2*entropyQuadraticCoeff a b w u z := by
  rw [risk_entropy_linear_residual hu hw,risk_correction_smooth_residual]
  ring

/-- The only true-strength dependence left in the two residuals is a
shifted Gaussian, which can be expanded once for many strength slabs. -/
theorem entropyResidual_common_L {a b w u z : ℝ} :
    entropyLinearCoeff a b w u z =
      (observationJet₀ u a z/2)*(2*z*riskMixRatio b w u z-2*b*u*riskMixPositive b w u z) ∧
    entropyQuadraticCoeff a b w u z =
      (observationJet₀ u a z/2)*(u*(riskMixRatio b w u z)^2) := by
  constructor <;> rw [observationJet_likelihood] <;>
    simp only [entropyLinearCoeff,entropyQuadraticCoeff] <;> ring

#print axioms gainFlux_obs_deriv
#print axioms risk_entropy_smooth_residual
#print axioms entropyResidual_common_L
end
end MathProofs.SequentialRobustLearning
