import MathProofs.OrderValueRareOptimize

namespace OrderValue
noncomputable section

def shiftPolyU (q e : ℝ) : ℝ :=
  18+39*q-11*q^2+2*q^3+6*e-20*e*q+5*e*q^2-3*e*q^3-e^2*q+e^2*q^3

def shiftPolyL (q e : ℝ) : ℝ :=
  50-22*q-4*q^2-32*e+18*e*q+8*e*q^2+
    6*e^2-e^2*q-5*e^2*q^2-e^3*q+e^3*q^2

lemma shifted_balance_coefficient_bounds {q e : ℝ}
    (ql : 1/4≤q) (qu : q≤13/50) (el : 0≤e) (eu : e≤1/100) :
    22≤25-11*q-2*q^2 ∧ 43≤shiftPolyL q e ∧
    (1-q)*shiftPolyU q e / ((25-11*q-2*q^2)*shiftPolyL q e) ≤ 1/40 := by
  have q0 : 0≤q := by linarith only [ql]
  have qh : q≤1 := by linarith only [qu]
  have eh : e≤1 := by linarith only [eu]
  have q2 : q^2≤(7/100:ℝ) := by
    have A := mul_le_mul qu qu q0 (by norm_num : (0:ℝ)≤13/50)
    nlinarith only [A]
  have q3 : q^3≤(1/40:ℝ) := by
    have A := mul_le_mul q2 qu q0 (by norm_num : (0:ℝ)≤7/100)
    nlinarith only [A]
  have e2 : e^2≤(1/100:ℝ) := by
    have A := mul_le_mul eu eh el (by norm_num : (0:ℝ)≤1/100)
    nlinarith only [A]
  have A : e*q^2≤(7/10000:ℝ) := by
    have R := mul_le_mul eu q2 (sq_nonneg q) (by norm_num : (0:ℝ)≤1/100)
    nlinarith only [R]
  have B : e^2*q^3≤(1/4000:ℝ) := by
    have R := mul_le_mul e2 q3 (pow_nonneg q0 _) (by norm_num : (0:ℝ)≤1/100)
    nlinarith only [R]
  have C : e^2*q≤(1/100:ℝ) := by
    simpa using mul_le_mul e2 qh q0 (by norm_num : (0:ℝ)≤1/100)
  have E : e^2*q^2≤(1/100:ℝ) := by
    have R : q^2≤1 := by linarith only [q2]
    simpa using mul_le_mul e2 R (sq_nonneg q) (by norm_num : (0:ℝ)≤1/100)
  have F : e^3*q≤(1/100:ℝ) := by
    have R := mul_le_mul_of_nonneg_right eh (mul_nonneg (sq_nonneg e) q0)
    nlinarith only [R,C]
  have U : shiftPolyU q e≤29 := by
    unfold shiftPolyU
    linarith only [qu,q3,eu,A,B,sq_nonneg q,mul_nonneg el q0,
      mul_nonneg el (pow_nonneg q0 3),mul_nonneg (sq_nonneg e) q0]
  have L : 43≤shiftPolyL q e := by
    unfold shiftPolyL
    linarith only [qu,q2,eu,C,E,F,mul_nonneg el q0,mul_nonneg el (sq_nonneg q),
      sq_nonneg e,mul_nonneg (pow_nonneg el 3) (sq_nonneg q)]
  have K : 22≤25-11*q-2*q^2 := by
    have TT := mul_le_mul qu qu q0 (by norm_num : (0:ℝ)≤13/50)
    nlinarith only [qu,TT]
  have KL := mul_le_mul K L (by norm_num : (0:ℝ)≤43) (by linarith only [K])
  have num : (1-q)*shiftPolyU q e≤(3/4)*29 := calc
    _ ≤ (1-q)*29 := mul_le_mul_of_nonneg_left U (by linarith only [qh])
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [ql]) (by norm_num)
  refine ⟨K,L,?_⟩
  apply (div_le_iff₀ (mul_pos (by linarith only [K]) (by linarith only [L]))).mpr
  linarith only [KL,num]

#print axioms shifted_balance_coefficient_bounds
end
end OrderValue
