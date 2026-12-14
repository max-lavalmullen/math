import MathProofs.SequentialRiskDerivativeAtZero

/-! Real hyperbolic derivatives for the finite-risk integrand in (9).
Their exponential growth fits the existing sub-Gaussian envelope. -/
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1000000

def realSech (x : ℝ) : ℝ := (Real.cosh x)⁻¹

theorem tanh_real_deriv (x : ℝ) : HasDerivAt Real.tanh (1-(Real.tanh x)^2) x := by
  have H := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  rw [show Real.tanh = Real.sinh / Real.cosh from funext Real.tanh_eq_sinh_div_cosh]
  convert H using 1
  simp only [Pi.div_apply]
  field_simp [(Real.cosh_pos x).ne']
  nlinarith only [Real.cosh_sq_sub_sinh_sq x]

theorem realSech_deriv (x : ℝ) : HasDerivAt realSech (-realSech x * Real.tanh x) x := by
  have H := (Real.hasDerivAt_cosh x).inv (Real.cosh_pos x).ne'
  convert H using 1
  unfold realSech
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos x).ne']
  simp only [pow_two,true_or]

def sechFirst (x : ℝ) : ℝ := -realSech x * Real.tanh x
def sechSecond (x : ℝ) : ℝ := realSech x * (2*(Real.tanh x)^2-1)
def sechThird (x : ℝ) : ℝ := realSech x * (5*Real.tanh x-6*(Real.tanh x)^3)

theorem sechFirst_deriv (x : ℝ) : HasDerivAt sechFirst (sechSecond x) x := by
  have H := (realSech_deriv x).neg.mul (tanh_real_deriv x)
  convert H using 1
  unfold sechSecond
  simp only [Pi.neg_apply]
  ring

theorem sechSecond_deriv (x : ℝ) : HasDerivAt sechSecond (sechThird x) x := by
  have H := (realSech_deriv x).mul (((tanh_real_deriv x).pow 2).const_mul 2 |>.sub_const 1)
  convert H using 1
  unfold sechThird
  simp only [Pi.pow_apply,Nat.reduceSub,Nat.cast_ofNat]
  ring

def hypRisk (d x : ℝ) : ℝ := (1/4+d^2)*Real.cosh x - d*Real.sinh x - realSech x/4
def hypRisk₁ (d x : ℝ) : ℝ := (1/4+d^2)*Real.sinh x - d*Real.cosh x - sechFirst x/4
def hypRisk₂ (d x : ℝ) : ℝ := (1/4+d^2)*Real.cosh x - d*Real.sinh x - sechSecond x/4
def hypRisk₃ (d x : ℝ) : ℝ := (1/4+d^2)*Real.sinh x - d*Real.cosh x - sechThird x/4

theorem hypRisk_deriv (d x : ℝ) : HasDerivAt (hypRisk d) (hypRisk₁ d x) x :=
  (((Real.hasDerivAt_cosh x).const_mul _).sub ((Real.hasDerivAt_sinh x).const_mul _)).sub
    ((realSech_deriv x).div_const _)

theorem hypRisk₁_deriv (d x : ℝ) : HasDerivAt (hypRisk₁ d) (hypRisk₂ d x) x :=
  (((Real.hasDerivAt_sinh x).const_mul _).sub ((Real.hasDerivAt_cosh x).const_mul _)).sub
    ((sechFirst_deriv x).div_const _)

theorem hypRisk₂_deriv (d x : ℝ) : HasDerivAt (hypRisk₂ d) (hypRisk₃ d x) x :=
  (((Real.hasDerivAt_cosh x).const_mul _).sub ((Real.hasDerivAt_sinh x).const_mul _)).sub
    ((sechSecond_deriv x).div_const _)

theorem localRiskIntegrand_eq_hypRisk (T t : ℕ) (a z d : ℝ) :
    localRiskIntegrand T t a z d = Real.exp (localLogBaseline T t a) *
      hypRisk d (localLogTilt T t a*z) := by
  rw [localRiskIntegrand_hyperbolic,hypRisk,realSech]
  ring

theorem sinh_abs_le_cosh (x : ℝ) : |Real.sinh x| ≤ Real.cosh x := by
  have h := Real.cosh_sq_sub_sinh_sq x
  rw [←sq_abs (Real.sinh x)] at h
  by_contra h'
  exact (not_lt_of_ge (by linarith only [h] : (Real.sinh x |> abs)^2 ≤ Real.cosh x^2))
    (pow_lt_pow_left₀ (lt_of_not_ge h') (Real.cosh_pos _).le two_ne_zero)

theorem tanh_abs_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh,abs_div,abs_of_pos (Real.cosh_pos x)]
  exact (div_le_one (Real.cosh_pos x)).2 (sinh_abs_le_cosh x)

theorem cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  have h₁ := Real.exp_le_exp.mpr (le_abs_self x)
  have h₂ := Real.exp_le_exp.mpr (neg_le_abs x)
  rw [Real.cosh_eq]
  linarith only [h₁,h₂]

theorem realSech_abs_le_one (x : ℝ) : |realSech x| ≤ 1 := by
  unfold realSech
  rw [abs_of_pos (inv_pos.mpr (Real.cosh_pos x))]
  exact inv_le_one_of_one_le₀ (Real.one_le_cosh x)

theorem hyperbolic_risk_jet_envelope {d x : ℝ} (hd : |d| ≤ 1/2) :
    |hypRisk d x| ≤ 4*Real.exp |x| ∧ |hypRisk₁ d x| ≤ 4*Real.exp |x| ∧
      |hypRisk₂ d x| ≤ 4*Real.exp |x| ∧ |hypRisk₃ d x| ≤ 4*Real.exp |x| := by
  have hC : |Real.cosh x| ≤ Real.exp |x| := by
    rw [abs_of_pos (Real.cosh_pos x)]
    exact cosh_le_exp_abs x
  have hS := (sinh_abs_le_cosh x).trans (cosh_le_exp_abs x)
  have he : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  have hz := Real.exp_nonneg |x|
  have hdq : d^2 ≤ (1/2:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg d) hd 2
  have hc : |(1/4:ℝ)+d^2| ≤ 1/2 := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [hdq]
  have hA (g : ℝ) (hg : |g| ≤ Real.exp |x|) : |(1/4+d^2)*g| ≤ (1/2)*Real.exp |x| := by
    rw [abs_mul]
    exact mul_le_mul hc hg (abs_nonneg _) (by norm_num)
  have hB (g : ℝ) (hg : |g| ≤ Real.exp |x|) : |d*g| ≤ (1/2)*Real.exp |x| := by
    rw [abs_mul]
    exact mul_le_mul hd hg (abs_nonneg _) (by norm_num)
  have hSe := realSech_abs_le_one x
  have hTa := tanh_abs_le_one x
  have hP : |Real.tanh x|^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hTa 2
  have hF : |sechFirst x| ≤ 1 := by
    unfold sechFirst
    rw [abs_mul,abs_neg]
    simpa using mul_le_mul hSe hTa (abs_nonneg _) zero_le_one
  have hS₂ : |sechSecond x| ≤ 1 := by
    unfold sechSecond
    rw [abs_mul]
    have hQ : |2*Real.tanh x^2-(1:ℝ)| ≤ 1 := by
      rw [sq_abs] at hP
      exact abs_le.mpr ⟨by nlinarith only [sq_nonneg (Real.tanh x)],by linarith only [hP]⟩
    simpa using mul_le_mul hSe hQ (abs_nonneg _) zero_le_one
  have hS₃ : |sechThird x| ≤ 11 := by
    unfold sechThird
    rw [abs_mul]
    have hQ : |5*Real.tanh x-6*Real.tanh x^3| ≤ 11 := by
      have h₁ := abs_sub (5*Real.tanh x) (6*Real.tanh x^3)
      rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 5),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)] at h₁
      have hPow : |Real.tanh x|^3 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hTa 3
      linarith only [h₁,hTa,hPow]
    simpa using mul_le_mul hSe hQ (abs_nonneg _) zero_le_one
  have hBnd {g k s : ℝ} (hg : |g| ≤ Real.exp |x|) (hk : |k| ≤ Real.exp |x|)
      (hs : |s| ≤ 11) : |(1/4+d^2)*g-d*k-s/4| ≤ 4*Real.exp |x| := by
    have H₁ := abs_sub ((1/4+d^2)*g-d*k) (s/4)
    have H₂ := abs_sub ((1/4+d^2)*g) (d*k)
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)] at H₁
    linarith only [H₁,H₂,hA g hg,hB k hk,hs,he]
  exact ⟨hBnd hC hS (hSe.trans (by norm_num)),hBnd hS hC (hF.trans (by norm_num)),
    hBnd hC hS (hS₂.trans (by norm_num)),hBnd hS hC hS₃⟩

#print axioms hypRisk₂_deriv
#print axioms hyperbolic_risk_jet_envelope
end
end MathProofs.SequentialRobustLearning
