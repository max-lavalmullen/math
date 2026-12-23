import MathProofs.SequentialOracleShortBoundsW39
import MathProofs.SequentialFixedStateCurvatureNormW39

open Set Complex
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1500000

def complexOracleSechW39 (t z : ℂ) : ℂ :=
  complexPhi z*Complex.exp (-(t^2/2))/(Complex.cosh (t*z))^3

def complexOraclePrefixNormW39 (a u z : ℂ) : ℂ :=
  2*a^4*u^3*complexOracleSechW39 (a*u) z

def oraclePrefixNormW39 (a u z : ℝ) : ℝ := 2*a^4*u^3*oracleSechDensity (a*u) z

theorem complexOracleSech_ofReal_w39 (t z : ℝ) :
    complexOracleSechW39 t z = (oracleSechDensity t z:ℂ) := by
  unfold complexOracleSechW39 oracleSechDensity oracleE
  rw [complexPhi_ofReal]
  push_cast <;> rfl

theorem complexOraclePrefixNorm_ofReal_w39 (a u z : ℝ) :
    complexOraclePrefixNormW39 a u z = (oraclePrefixNormW39 a u z:ℂ) := by
  unfold complexOraclePrefixNormW39 oraclePrefixNormW39
  rw [show (a:ℂ)*(u:ℂ)=((a*u:ℝ):ℂ) by push_cast; rfl,complexOracleSech_ofReal_w39]
  push_cast <;> rfl

theorem differentiableAt_complexOracleSech_w39 {T Z : ℂ → ℂ} {x : ℂ}
    (hT : DifferentiableAt ℂ T x) (hZ : DifferentiableAt ℂ Z x)
    (h : |(T x*Z x).im| ≤ 1) :
    DifferentiableAt ℂ (fun t ↦ complexOracleSechW39 (T t) (Z t)) x := by
  have hC := pow_ne_zero 3 (complex_cosh_nonzero_of_im h)
  unfold complexOracleSechW39 complexPhi
  fun_prop (disch := first | assumption | positivity)

theorem differentiableAt_complexOraclePrefixNorm_w39 (a : ℝ) {U Z : ℂ → ℂ} {x : ℂ}
    (hU : DifferentiableAt ℂ U x) (hZ : DifferentiableAt ℂ Z x)
    (h : |((a:ℂ)*U x*Z x).im| ≤ 1) :
    DifferentiableAt ℂ (fun t ↦ complexOraclePrefixNormW39 a (U t) (Z t)) x := by
  have hO := differentiableAt_complexOracleSech_w39
    (by fun_prop : DifferentiableAt ℂ (fun t ↦ (a:ℂ)*U t) x) hZ h
  unfold complexOraclePrefixNormW39
  fun_prop

private theorem oracle_complex_exp_norm_w39 {t : ℂ} (h : |t.im| ≤ 1) :
    ‖Complex.exp (-(t^2/2))‖ ≤ 2 := by
  have H := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at H
  rw [Complex.norm_exp,Complex.neg_re,Complex.div_ofNat_re,pow_two,Complex.mul_re]
  have hE : -((t.re*t.re-t.im*t.im)/2) ≤ (1:ℝ)/2 := by nlinarith only [H,sq_nonneg t.re]
  refine (Real.exp_le_exp.mpr hE).trans ?_
  have X : (Real.exp (1/2))^2 ≤ (2:ℝ)^2 := by
    rw [pow_two,←Real.exp_add,show (1/2:ℝ)+1/2=1 by norm_num]
    linarith [Real.exp_one_lt_d9]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) X

theorem complexOracleSech_norm_w39 {t z : ℂ} (ht : |t.im| ≤ 1) (hz : |z.im| ≤ 2/5)
    (h : |(t*z).im| ≤ 1) : ‖complexOracleSechW39 t z‖ ≤ 16 := by
  have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (complex_cosh_norm_ge_half h) 3
  have hd : 0 < ‖Complex.cosh (t*z)‖^3 :=
    pow_pos (norm_pos_iff.mpr (complex_cosh_nonzero_of_im h)) 3
  unfold complexOracleSechW39
  rw [norm_div,norm_mul,norm_pow,div_le_iff₀ hd]
  have H := mul_le_mul (complexPhi_norm_for_curvature_w39 hz) (oracle_complex_exp_norm_w39 ht)
    (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  linarith only [H,hc]

theorem complexOraclePrefixNorm_norm_w39 {a : ℝ} {u z : ℂ} (ha : |a| ≤ 11/4)
    (hu : ‖u‖ ≤ 21/20) (ht : |((a:ℂ)*u).im| ≤ 1) (hz : |z.im| ≤ 2/5)
    (h : |((a:ℂ)*u*z).im| ≤ 1) : ‖complexOraclePrefixNormW39 a u z‖ ≤ 2200 := by
  have hA : ‖(a:ℂ)‖ ≤ 11/4 := by simpa using ha
  unfold complexOraclePrefixNormW39
  simp only [norm_mul,norm_pow,show ‖(2:ℂ)‖=2 by norm_num]
  calc
    _ ≤ 2*((11/4:ℝ)^4)*((21/20:ℝ)^3)*16 :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA 4)
        (by norm_num)) (pow_le_pow_left₀ (norm_nonneg _) hu 3) (by positivity) (by positivity))
        (complexOracleSech_norm_w39 ht hz h) (norm_nonneg _) (by positivity)
    _ ≤ _ := by norm_num

#print axioms complexOracleSech_norm_w39
#print axioms differentiableAt_complexOraclePrefixNorm_w39
end
end MathProofs.SequentialRobustLearning
