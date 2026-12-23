import MathProofs.SequentialGaussianStateError
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Exact evaluation-strength jets of Appendix (10). The training forecast
is held fixed; no parameter of the forecast is differentiated here. -/
open scoped Topology
open Filter Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

def shiftedPhi (q a z : ℝ) : ℝ := phi (z-q*a)
def shiftedPhi₁ (q a z : ℝ) : ℝ := q*(z-q*a)*shiftedPhi q a z
def shiftedPhi₂ (q a z : ℝ) : ℝ := q^2*((z-q*a)^2-1)*shiftedPhi q a z

theorem hasDerivAt_phi (z : ℝ) : HasDerivAt phi (-z*phi z) z := by
  unfold phi
  have H := (((hasDerivAt_pow 2 z).neg.div_const (2:ℝ)).exp).div_const (Real.sqrt (2*Real.pi))
  convert H using 1 <;> simp only [Pi.neg_apply] <;> ring

theorem shiftedPhi_deriv (q a z : ℝ) :
    HasDerivAt (fun x ↦ shiftedPhi q x z) (shiftedPhi₁ q a z) a := by
  have hL := ((hasDerivAt_id a).const_mul q).const_sub z
  have H := (hasDerivAt_phi (z-q*a)).comp a hL
  convert H using 1 <;> simp only [shiftedPhi₁,shiftedPhi] <;> ring

theorem shiftedPhi₁_deriv (q a z : ℝ) :
    HasDerivAt (fun x ↦ shiftedPhi₁ q x z) (shiftedPhi₂ q a z) a := by
  have hL := ((hasDerivAt_id a).const_mul q).const_sub z
  have H := (hL.const_mul q).mul (shiftedPhi_deriv q a z)
  convert H using 1 <;> simp only [shiftedPhi₂,shiftedPhi₁,id_eq] <;> ring

def oracleJet₀ (k a : ℝ) : ℝ := Real.tanh (k*a) / 2
def oracleJet₁ (k a : ℝ) : ℝ := k / (2*(Real.cosh (k*a))^2)
def oracleJet₂ (k a : ℝ) : ℝ := -(k^2) * Real.tanh (k*a) / (Real.cosh (k*a))^2

theorem oracleJet₀_deriv (k a : ℝ) :
    HasDerivAt (oracleJet₀ k) (oracleJet₁ k a) a := by
  let C := Real.cosh (k*a)
  have hC : C ≠ 0 := (Real.cosh_pos _).ne'
  have hL := (hasDerivAt_id a).const_mul k
  have hS := (Real.hasDerivAt_sinh (k*a)).comp a hL
  have hD := (Real.hasDerivAt_cosh (k*a)).comp a hL
  have H := (hS.fun_div hD hC).div_const (2:ℝ)
  unfold oracleJet₀
  simp_rw [Real.tanh_eq_sinh_div_cosh]
  convert H using 1
  unfold oracleJet₁
  simp only [Function.comp_apply,id_eq,mul_one]
  have hh := Real.cosh_sq_sub_sinh_sq (k*a)
  field_simp [show Real.cosh (k*a) ≠ 0 from hC]
  linear_combination -2*k*Real.cosh (k*a)^2*hh

theorem oracleJet₁_deriv (k a : ℝ) :
    HasDerivAt (oracleJet₁ k) (oracleJet₂ k a) a := by
  have hc : Real.cosh (k*a) ≠ 0 := (Real.cosh_pos _).ne'
  have hL := (hasDerivAt_id a).const_mul k
  have hD := (Real.hasDerivAt_cosh (k*a)).comp a hL
  have hQ := (hD.pow 2).const_mul (2:ℝ)
  have hN : 2*Real.cosh (k*a)^2 ≠ 0 := by positivity
  have H := (hasDerivAt_const a k).fun_div hQ hN
  convert H using 1
  unfold oracleJet₂
  rw [Real.tanh_eq_sinh_div_cosh]
  simp only [Function.comp_apply,Pi.pow_apply,Pi.mul_apply,id_eq,mul_one]
  field_simp [hc]
  ring

def observationJet₀ (u a z : ℝ) : ℝ := shiftedPhi u a z + shiftedPhi (-u) a z
def observationJet₁ (u a z : ℝ) : ℝ := shiftedPhi₁ u a z + shiftedPhi₁ (-u) a z
def observationJet₂ (u a z : ℝ) : ℝ := shiftedPhi₂ u a z + shiftedPhi₂ (-u) a z

theorem observationJet₀_deriv (u a z : ℝ) :
    HasDerivAt (fun x ↦ observationJet₀ u x z) (observationJet₁ u a z) a :=
  (shiftedPhi_deriv u a z).add (shiftedPhi_deriv (-u) a z)

theorem observationJet₁_deriv (u a z : ℝ) :
    HasDerivAt (fun x ↦ observationJet₁ u x z) (observationJet₂ u a z) a :=
  (shiftedPhi₁_deriv u a z).add (shiftedPhi₁_deriv (-u) a z)

def lossJet₀ (u a z d : ℝ) : ℝ :=
  observationJet₀ u a z * (oracleJet₀ (u*z) a-d)^2
def lossJet₁ (u a z d : ℝ) : ℝ :=
  observationJet₁ u a z * (oracleJet₀ (u*z) a-d)^2 +
  2*observationJet₀ u a z*(oracleJet₀ (u*z) a-d)*oracleJet₁ (u*z) a
def lossJet₂ (u a z d : ℝ) : ℝ :=
  observationJet₂ u a z * (oracleJet₀ (u*z) a-d)^2 +
  4*observationJet₁ u a z*(oracleJet₀ (u*z) a-d)*oracleJet₁ (u*z) a +
  2*observationJet₀ u a z*((oracleJet₁ (u*z) a)^2+(oracleJet₀ (u*z) a-d)*oracleJet₂ (u*z) a)

theorem lossJet₀_deriv (u a z d : ℝ) :
    HasDerivAt (fun x ↦ lossJet₀ u x z d) (lossJet₁ u a z d) a := by
  have hD := (oracleJet₀_deriv (u*z) a).sub_const d
  have H := (observationJet₀_deriv u a z).mul (hD.pow 2)
  convert H using 1 <;> simp only [lossJet₁,Nat.cast_ofNat,Pi.pow_apply,Pi.mul_apply] <;> ring

theorem lossJet₁_deriv (u a z d : ℝ) :
    HasDerivAt (fun x ↦ lossJet₁ u x z d) (lossJet₂ u a z d) a := by
  have hp := observationJet₀_deriv u a z
  have hq := observationJet₁_deriv u a z
  have hx := (oracleJet₀_deriv (u*z) a).sub_const d
  have hy := oracleJet₁_deriv (u*z) a
  have H := (hq.mul (hx.pow 2)).add (((hp.const_mul (2:ℝ)).mul hx).mul hy)
  convert H using 1 <;> simp only [lossJet₂,Nat.cast_ofNat,Pi.pow_apply,Pi.mul_apply] <;> ring

theorem gaussianMarginal_stateJet (a s z : ℝ) (hs : 0 ≤ s) :
    gaussianMarginal a s z = observationJet₀ (Real.sqrt s) a z / 2 := by
  rw [(gaussian_joint_oracle a s z hs).1]
  unfold observationJet₀ shiftedPhi
  congr 1
  rw [mul_comm (Real.sqrt s) a,show z - -Real.sqrt s * a = z + a*Real.sqrt s by ring]

theorem gaussianOracle_stateJet (a s z : ℝ) :
    gaussianOracle a s z = oracleJet₀ (Real.sqrt s*z) a := by
  unfold gaussianOracle oracleJet₀
  rw [show a*Real.sqrt s*z = Real.sqrt s*z*a by ring]

theorem gaussian_pointwise_risk_stateJet (u a z d : ℝ) (hu : 0 ≤ u) :
    gaussianMarginal a (u^2) z * (gaussianOracle a (u^2) z-d)^2 = lossJet₀ u a z d / 2 := by
  rw [gaussianMarginal_stateJet _ _ _ (sq_nonneg _),gaussianOracle_stateJet,Real.sqrt_sq hu]
  unfold lossJet₀
  ring

#print axioms gaussian_pointwise_risk_stateJet
#print axioms lossJet₀_deriv
#print axioms lossJet₁_deriv
end
end MathProofs.SequentialRobustLearning
