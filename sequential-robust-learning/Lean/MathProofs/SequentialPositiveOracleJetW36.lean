import MathProofs.SequentialShiftedStateIntegratedW35
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open scoped Topology
open MeasureTheory Set Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 3000000

def oracleE (s : ℝ) := Real.exp (-(s^2/2))
def oracleSechDensity (s z : ℝ) := phi z * oracleE s / Real.cosh (s*z)^3
def oracleFirstPositive (a u z : ℝ) := 2*a*u^3*oracleSechDensity (a*u) z
def oracleZeroSlopeFlux (a u z : ℝ) :=
  u^2 * phi z * (gapLikelihoodOdd a u z +
    oracleE (a*u) * Real.sinh (a*u*z)/Real.cosh (a*u*z)^2)

private theorem oracleZeroForecast (u z : ℝ) (hu : 0 ≤ u) :
    saddleForecast 0 (1/2) (u^2) z = 0 := by
  rw [saddleForecast_riskMixRatio hu (by norm_num : (1:ℝ)/2 ∈ Ioo 0 1)]
  simp [riskMixRatio,gapLikelihoodOdd]

private theorem oracleZeroKernel (a u z : ℝ) (hu : 0 ≤ u) :
    realAppendixKernel 0 a 0 (1/2) u z =
      u*phi z*(gapLikelihood a u z-oracleE (a*u)/Real.cosh (a*u*z)) := by
  rw [realRiskKernel_likelihood hu (by norm_num : (1:ℝ)/2 ∈ Ioo 0 1)]
  simp only [riskMixRatio,gapLikelihoodOdd,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,
    zero_div,neg_zero,Real.exp_zero,Real.sinh_zero,mul_zero,sub_zero,one_mul]
  unfold gapLikelihood oracleE
  rw [show (a*u)^2=a^2*u^2 by ring]
  have h := Real.cosh_sq_sub_sinh_sq (a*u*z)
  field_simp [Real.exp_ne_zero (-(a^2*u^2/2)),(Real.cosh_pos (a*u*z)).ne']
  rw [show -(a^2*u^2)/2=-(a^2*u^2/2) by ring]
  linear_combination (-phi z*u*Real.exp (-(a^2*u^2/2))^3*Real.cosh (a*u*z)^2) * h

private theorem oracleE_deriv (a u : ℝ) :
    HasDerivAt (fun x ↦ oracleE (x*u)) (-a*u^2*oracleE (a*u)) a := by
  have h := ((((hasDerivAt_id a).mul_const u).pow 2).div_const (2:ℝ)).neg.exp
  convert h using 1
  norm_num [oracleE,Pi.pow_apply]
  ring

private theorem oracleZeroSlope_point (a u z : ℝ) (hu : 0 ≤ u) :
    realAppendixKernel 1 a 0 (1/2) u z =
      u^2*phi z* (z*gapLikelihoodOdd a u z-a*u*gapLikelihood a u z +
        oracleE (a*u)*(a*u/Real.cosh (a*u*z)+z*Real.sinh (a*u*z)/Real.cosh (a*u*z)^2)) := by
  let C := Real.cosh (a*u*z)
  let S := Real.sinh (a*u*z)
  let E := oracleE (a*u)
  have hE := oracleE_deriv a u
  have hC := (Real.hasDerivAt_cosh (a*u*z)).comp a
    (((hasDerivAt_id a).mul_const u).mul_const z)
  have hL : HasDerivAt (fun x ↦ gapLikelihood x u z) (u*z*E*S-a*u^2*E*C) a := by
    convert hE.mul hC using 1
    · funext x
      simp only [gapLikelihood,oracleE,Function.comp_apply,Pi.mul_apply,id_eq]
      rw [show (x*u)^2=x^2*u^2 by ring]
    · dsimp [E,C,S]
      ring
  have hQ := hE.div hC (Real.cosh_pos (a*u*z)).ne'
  have hK := ((hL.sub hQ).const_mul (u*phi z))
  have hK' : HasDerivAt (fun x ↦ realAppendixKernel 0 x 0 (1/2) u z)
      (realAppendixKernel 1 a 0 (1/2) u z) a := by
    convert ((lossJet₀_deriv u a z (saddleForecast 0 (1/2) (u^2) z)).const_mul (2*u)) using 1
  have eqf : (fun x ↦ realAppendixKernel 0 x 0 (1/2) u z) =
      (fun x ↦ u*phi z*(gapLikelihood x u z-oracleE (x*u)/Real.cosh (x*u*z))) :=
    funext fun x ↦ oracleZeroKernel x u z hu
  rw [eqf] at hK'
  simp only [Pi.sub_apply,Pi.div_apply,Function.comp_apply,id_eq,one_mul] at hK
  change HasDerivAt (fun x ↦ u*phi z*(gapLikelihood x u z-oracleE (x*u)/Real.cosh (x*u*z))) _ a at hK
  have hK'' := hK
  rw [hK'.unique hK'']
  change u*phi z*((u*z*E*S-a*u^2*E*C)-((-a*u^2*E)*C-E*(S*(u*z)))/C^2) = _
  unfold gapLikelihood gapLikelihoodOdd
  rw [show a^2*u^2=(a*u)^2 by ring]
  change _ = u^2*phi z*(z*(E*S)-a*u*(E*C)+E*(a*u/C+z*S/C^2))
  field_simp [(show C ≠ 0 from (Real.cosh_pos _).ne')] <;> ring

/-- The actual signed baseline first jet is a positive kernel minus an exact
observation divergence. This avoids subtracting two nearly equal quadratures. -/
theorem oracleZeroSlopeFlux_deriv (a u z : ℝ) (hu : 0 ≤ u) :
    HasDerivAt (oracleZeroSlopeFlux a u)
      (oracleFirstPositive a u z-realAppendixKernel 1 a 0 (1/2) u z) z := by
  let C := Real.cosh (a*u*z)
  let S := Real.sinh (a*u*z)
  have hc := (Real.hasDerivAt_cosh (a*u*z)).comp z ((hasDerivAt_id z).const_mul (a*u))
  have hs := (Real.hasDerivAt_sinh (a*u*z)).comp z ((hasDerivAt_id z).const_mul (a*u))
  have hQ := (hs.const_mul (oracleE (a*u))).div (hc.pow 2)
    (pow_ne_zero _ (Real.cosh_pos (a*u*z)).ne')
  have h := (((hasDerivAt_phi z).mul ((gapLikelihoodOdd_obs_deriv a u z).add hQ)).const_mul (u^2))
  convert h using 1
  · funext x
    unfold oracleZeroSlopeFlux
    simp only [Function.comp_apply, Pi.pow_apply, Pi.div_apply, Pi.mul_apply, Pi.add_apply]
    ring
  · rw [oracleZeroSlope_point a u z hu]
    simp only [oracleFirstPositive,oracleSechDensity]
    unfold gapLikelihood gapLikelihoodOdd
    rw [show a^2*u^2=(a*u)^2 by ring]
    simp only [Function.comp_apply,Pi.pow_apply,Pi.add_apply,Pi.div_apply,one_mul,mul_one]
    unfold oracleE
    norm_num
    field_simp [(Real.cosh_pos (a*u*z)).ne']
    have hc₀ := Real.cosh_sq_sub_sinh_sq (a*u*z)
    rw [show -((a*u)^2)/2=-((a*u)^2/2) by ring]
    linear_combination (-2*a*u^3*phi z*Real.exp (-((a*u)^2/2))*Real.cosh (a*u*z)^9) * hc₀

#print axioms oracleZeroSlopeFlux_deriv
end
end MathProofs.SequentialRobustLearning
