import MathProofs.SequentialLocalLikelihoodLimits

/-! Exact fair-reference form of the finite marginal, oracle and score
at the actual local parameter and standardized count. -/
open scoped BigOperators
open MeasureTheory Set Finset
namespace MathProofs.SequentialRobustLearning
noncomputable section

def localMarginalRatio (T t : ℕ) (a z : ℝ) : ℝ :=
  Real.exp (localLogBaseline T t a) * Real.cosh (localLogTilt T t a*z)

def localOracle (T t : ℕ) (a z : ℝ) : ℝ :=
  Real.tanh (localLogTilt T t a*z)/2

theorem local_countLikelihood_exp {T t k : ℕ} {a : ℝ} (ht : 0 < t) (hk : k ≤ t)
    (ha : |localAccuracy T a| < 1) (state : Bool) :
    countLikelihood (localAccuracy T a) t k state =
    fairCount t k * Real.exp (localLogBaseline T t a +
      (if state then 1 else -1) * localLogTilt T t a * normalizedCount t k) := by
  rw [countLikelihood_eq_fair_mul_relative _ _ _ _ hk,relativeCount_local_affine ht hk ha]

theorem local_countProbability_marginal {T t k : ℕ} {a : ℝ} (ht : 0 < t) (hk : k ≤ t)
    (ha : |localAccuracy T a| < 1) :
    countProbability (localAccuracy T a) t k =
      fairCount t k * localMarginalRatio T t a (normalizedCount t k) := by
  rw [countProbability,local_countLikelihood_exp ht hk ha,local_countLikelihood_exp ht hk ha]
  simp only [Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,neg_mul]
  rw [localMarginalRatio,Real.cosh_eq,Real.exp_add,Real.exp_add]
  ring

theorem local_countOracle_tanh {T t k : ℕ} {a : ℝ} (ht : 0 < t) (hk : k ≤ t)
    (ha : |localAccuracy T a| < 1) :
    countOracle (localAccuracy T a) t k = localOracle T t a (normalizedCount t k) := by
  have hfair : 0 < fairCount t k := by
    rw [fairCount_formula t k hk]
    have hchoose : (0:ℝ) < (t.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
    positivity
  rw [countOracle,local_countLikelihood_exp ht hk ha,local_countLikelihood_exp ht hk ha]
  simp only [Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,neg_mul]
  rw [localOracle,Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq,Real.exp_add,Real.exp_add]
  let u := Real.exp (localLogBaseline T t a)
  let w := localLogTilt T t a * normalizedCount t k
  have hs : 0 < Real.exp w + Real.exp (-w) := by positivity
  have hu : 0 < u := Real.exp_pos _
  change (fairCount t k * (u * Real.exp w)-fairCount t k * (u * Real.exp (-w))) /
    (2*(fairCount t k*(u*Real.exp w)+fairCount t k*(u*Real.exp (-w)))) =
    ((Real.exp w-Real.exp (-w))/2/((Real.exp w+Real.exp (-w))/2))/2
  rw [show fairCount t k * (u * Real.exp w)+fairCount t k * (u*Real.exp (-w)) =
    fairCount t k*u*(Real.exp w+Real.exp (-w)) by ring]
  field_simp [hfair.ne',hs.ne',hu.ne']
  <;> ring

theorem local_countTerminalRisk_fairIntegral {T t : ℕ} {a : ℝ} (ht : 0 < t)
    (ha : |localAccuracy T a| < 1) (d : ℝ → ℝ) :
    terminalCountRisk t (localAccuracy T a) (fun k ↦ d (normalizedCount t k)) =
    ∫ z, localMarginalRatio T t a z * (localOracle T t a z-d z)^2 ∂fairLaw t := by
  rw [fairLaw_integral_real,terminalCountRisk]
  apply sum_congr rfl
  intro k hk
  have hkt := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [local_countProbability_marginal ht hkt ha,local_countOracle_tanh ht hkt ha,mul_assoc]

#print axioms local_countProbability_marginal
#print axioms local_countOracle_tanh
#print axioms local_countTerminalRisk_fairIntegral
end
end MathProofs.SequentialRobustLearning
