import MathProofs.SequentialLocalLikelihoodLimits

/-! Exact first and second strength derivatives in the actual local experiment. -/
open scoped Topology
open Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section

def localVariance (T : ℕ) (a : ℝ) : ℝ := 1-a^2/(T:ℝ)
def timeRatio (T t : ℕ) : ℝ := (t:ℝ)/(T:ℝ)

theorem localVariance_eq (T : ℕ) (a : ℝ) :
    localVariance T a = 1-(localAccuracy T a)^2 := by
  rw [localVariance,localAccuracy,div_pow,Real.sq_sqrt (by positivity)]

theorem localVariance_pos {T : ℕ} {a : ℝ} (ha : |localAccuracy T a| < 1) :
    0 < localVariance T a := by
  rw [localVariance_eq]
  nlinarith [abs_nonneg (localAccuracy T a), sq_abs (localAccuracy T a)]

theorem localVariance_deriv (T : ℕ) (a : ℝ) :
    HasDerivAt (localVariance T) (-2*a/(T:ℝ)) a := by
  convert (((hasDerivAt_id a).pow 2).div_const (T:ℝ)).const_sub 1 using 1
  simp only [id_eq]
  ring

theorem localLogBaseline_deriv {T t : ℕ} {a : ℝ} (ha : |localAccuracy T a| < 1) :
    HasDerivAt (localLogBaseline T t) (-timeRatio T t*a/localVariance T a) a := by
  have H := ((Real.hasDerivAt_log (localVariance_pos ha).ne').comp a
    (localVariance_deriv T a)).const_mul ((t:ℝ)/2)
  convert H using 1
  · ext b
    simp [localVariance_eq,localLogBaseline]
  · unfold timeRatio
    ring

theorem localLogBaseline_deriv2 {T t : ℕ} {a : ℝ} (ha : |localAccuracy T a| < 1) :
    HasDerivAt (fun b ↦ -timeRatio T t*b/localVariance T b)
      (-timeRatio T t*(1+a^2/(T:ℝ))/(localVariance T a)^2) a := by
  have H := ((hasDerivAt_id a).const_mul (-timeRatio T t)).div
    (localVariance_deriv T a) (localVariance_pos ha).ne'
  convert H using 1
  simp only [mul_one,id_eq]
  unfold localVariance
  ring

theorem localAccuracy_deriv (T : ℕ) (a : ℝ) :
    HasDerivAt (localAccuracy T) (1/Real.sqrt (T:ℝ)) a := by
  exact (hasDerivAt_id a).div_const _

theorem localLogTilt_deriv {T t : ℕ} {a : ℝ} (hT : 0 < T)
    (ha : |localAccuracy T a| < 1) :
    HasDerivAt (localLogTilt T t) (Real.sqrt (timeRatio T t)/localVariance T a) a := by
  have hn : (Real.sqrt (T:ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hT)).ne'
  have hp : 1+localAccuracy T a ≠ 0 := by linarith [(abs_lt.mp ha).1]
  have hm : 1-localAccuracy T a ≠ 0 := by linarith [(abs_lt.mp ha).2]
  have P := (Real.hasDerivAt_log hp).comp a ((localAccuracy_deriv T a).const_add 1)
  have M := (Real.hasDerivAt_log hm).comp a ((localAccuracy_deriv T a).const_sub 1)
  have H := ((P.sub M).div_const (2:ℝ)).const_mul (Real.sqrt (t:ℝ))
  convert H using 1
  simp only [timeRatio, Real.sqrt_div (by positivity : (0:ℝ) ≤ t), localVariance_eq]
  have hv : 1-localAccuracy T a ^ 2 ≠ 0 := by
    rw [← localVariance_eq]
    exact (localVariance_pos ha).ne'
  (field_simp [hn,hp,hm,hv]; ring)

theorem localLogTilt_deriv2 {T t : ℕ} {a : ℝ} (ha : |localAccuracy T a| < 1) :
    HasDerivAt (fun b ↦ Real.sqrt (timeRatio T t)/localVariance T b)
      (Real.sqrt (timeRatio T t)*(2*a/(T:ℝ))/(localVariance T a)^2) a := by
  have H := (hasDerivAt_const a (Real.sqrt (timeRatio T t))).div
    (localVariance_deriv T a) (localVariance_pos ha).ne'
  convert H using 1
  ring

#print axioms localLogBaseline_deriv
#print axioms localLogBaseline_deriv2
#print axioms localLogTilt_deriv
#print axioms localLogTilt_deriv2
end
end MathProofs.SequentialRobustLearning
