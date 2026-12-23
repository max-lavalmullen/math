import MathProofs.OrderValueRareShiftIdentity

namespace OrderValue
noncomputable section

theorem shifted_balance_admissible {q e : ℝ} (ql : 1/4≤q) (qu : q≤13/50)
    (e0 : 0≤e) (e1 : e≤1/100) :
    0<shiftDiv q e ∧ 2*e≤shiftMean q e ∧ shiftMean q e≤1 ∧
    0≤shiftShoulderMean q e ∧ shiftShoulderMean q e≤1 := by
  have q0 : 0≤q := by linarith only [ql]
  have q1 : q≤1 := by linarith only [qu]
  have eq0 : 0≤e*q := mul_nonneg e0 q0
  have eq1 : e*q≤1/100 := by
    have M := mul_le_mul e1 q1 q0 (by norm_num : (0:ℝ)≤1/100)
    linarith only [M]
  have eh : e≤1 := by linarith only [e1]
  have e2q0 : 0≤e^2*q := mul_nonneg (sq_nonneg e) q0
  have e2q1 : e^2*q≤1/100 := by
    have M := mul_le_mul_of_nonneg_right eh eq0
    nlinarith only [M,eq1]
  have d0 : 5≤shiftDiv q e := by unfold shiftDiv; linarith only [qu,e1,eq0]
  have d1 : shiftDiv q e≤6 := by unfold shiftDiv; linarith only [ql,e0,eq1]
  have dp : 0<shiftDiv q e := by linarith only [d0]
  refine ⟨dp,?_,?_,?_,?_⟩
  · have M : 2*e*shiftDiv q e≤(2/100)*6 := by
      have E : 2*e≤(2/100:ℝ) := by linarith only [e1]
      exact mul_le_mul E d1 dp.le (by norm_num)
    apply (le_div_iff₀ dp).mpr
    nlinarith only [M,qu,eq0,e2q1]
  · apply (div_le_iff₀ dp).mpr
    nlinarith only [ql,eq1,e2q0,d0]
  · exact div_nonneg (by linarith only [eq1]) dp.le
  · apply (div_le_iff₀ dp).mpr
    linarith only [eq0,d0]

#print axioms shifted_balance_admissible
end
end OrderValue
