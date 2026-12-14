import MathProofs.SequentialActualStrengthJet
import MathProofs.SequentialLocalPosterior

/-! The manuscript's equation (9) and the exact slope at zero before summing over dates. -/
open scoped BigOperators
open Finset Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section

def localRiskIntegrand (T t : ℕ) (a z d : ℝ) : ℝ :=
  localMarginalRatio T t a z * (localOracle T t a z-d)^2

theorem localRiskIntegrand_hyperbolic (T t : ℕ) (a z d : ℝ) :
    localRiskIntegrand T t a z d = Real.exp (localLogBaseline T t a) *
      ((Real.cosh (localLogTilt T t a*z)-(Real.cosh (localLogTilt T t a*z))⁻¹)/4 +
        d^2*Real.cosh (localLogTilt T t a*z)-d*Real.sinh (localLogTilt T t a*z)) := by
  rw [localRiskIntegrand,localMarginalRatio,localOracle,mul_assoc,risk_hyperbolic_identity]

private theorem tanh_deriv_zero : HasDerivAt Real.tanh 1 0 := by
  have H := (Real.hasDerivAt_sinh 0).div (Real.hasDerivAt_cosh 0) (by simp)
  rw [show Real.tanh = Real.sinh / Real.cosh from funext Real.tanh_eq_sinh_div_cosh]
  simpa using H

theorem localRiskIntegrand_deriv_zero {T t : ℕ} (hT : 0 < T) (z d : ℝ) :
    HasDerivAt (fun a ↦ localRiskIntegrand T t a z d) (-Real.sqrt (timeRatio T t)*z*d) 0 := by
  have hx : |localAccuracy T 0| < 1 := by simp [localAccuracy]
  have ha0 : localLogBaseline T t 0 = 0 := by simp [localLogBaseline,localAccuracy]
  have hb0 : localLogTilt T t 0 = 0 := by simp [localLogTilt,localAccuracy]
  have hab : HasDerivAt (localLogBaseline T t) 0 0 := by
    simpa using localLogBaseline_deriv (t := t) hx
  have hbk : HasDerivAt (fun a ↦ localLogTilt T t a*z) (Real.sqrt (timeRatio T t)*z) 0 := by
    simpa [localVariance] using (localLogTilt_deriv (t := t) hT hx).mul_const z
  have hcosh : HasDerivAt (fun a ↦ Real.cosh (localLogTilt T t a*z)) 0 0 := by
    have H := (Real.hasDerivAt_cosh (localLogTilt T t 0*z)).comp 0 hbk
    simpa [hb0,Function.comp_def] using H
  have htanh : HasDerivAt (localOracle T t · z) (Real.sqrt (timeRatio T t)*z/2) 0 := by
    have H : HasDerivAt Real.tanh 1 (localLogTilt T t 0*z) := by simpa [hb0] using tanh_deriv_zero
    simpa [localOracle,Function.comp_def] using ((H.comp 0 hbk).div_const (2:ℝ))
  have hmass : HasDerivAt (localMarginalRatio T t · z) 0 0 := by
    have H := (hab.exp).mul hcosh
    simpa [localMarginalRatio] using H
  have H := hmass.mul ((htanh.sub_const d).pow 2)
  convert H using 1
  simp [localMarginalRatio,localOracle,ha0,hb0]
  ring

/-- The actual normalized finite count risk has the exact zero-strength slope
for every fixed count forecast, without a fitted or assumed derivative. -/
theorem terminalCountRisk_local_deriv_zero {T t : ℕ} (hT : 0 < T) (ht : 0 < t) (d : ℕ → ℝ) :
    HasDerivAt (fun a ↦ terminalCountRisk t (localAccuracy T a) d)
      (∑ k ∈ range (t+1), fairCount t k*(-Real.sqrt (timeRatio T t)*normalizedCount t k*d k)) 0 := by
  have hpos : ∀ᶠ a : ℝ in nhds 0, |localAccuracy T a| < 1 := by
    have hc := (localAccuracy_deriv T 0).continuousAt.abs
    have hp : |localAccuracy T 0| < (1:ℝ) := by simp [localAccuracy]
    exact hc.eventually (p := fun y ↦ y < 1) (gt_mem_nhds hp)
  have hF : ∀ k ∈ range (t+1), HasDerivAt
      (fun a ↦ fairCount t k * localRiskIntegrand T t a (normalizedCount t k) (d k))
      (fairCount t k*(-Real.sqrt (timeRatio T t)*normalizedCount t k*d k)) 0 :=
    fun k _ ↦ (localRiskIntegrand_deriv_zero hT (normalizedCount t k) (d k)).const_mul _
  apply (HasDerivAt.fun_sum hF).congr_of_eventuallyEq
  filter_upwards [hpos] with a ha
  unfold terminalCountRisk
  apply sum_congr rfl
  intro k hk
  have hk' := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [local_countProbability_marginal ht hk' ha,local_countOracle_tanh ht hk' ha,
    localRiskIntegrand,mul_assoc]

#print axioms localRiskIntegrand_hyperbolic
#print axioms localRiskIntegrand_deriv_zero
#print axioms terminalCountRisk_local_deriv_zero
end
end MathProofs.SequentialRobustLearning
