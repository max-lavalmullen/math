import MathProofs.OrderValueSharpGlobal.Core.SimpleBase
namespace OrderValue
set_option maxHeartbeats 4000000
theorem simplified_eq_replay {a b k p w y z d : ℝ}
    (ha : a ≠ 0) (hb : b + -a ≠ 0) (hc : 1 + -b ≠ 0)
    (ht : ((a+y)+-((b*p)+w)) * (2 : ℝ)⁻¹ ≠ 0) :
    simplifiedExpr a b k p w y z d = replayExpr a b k p w y z d := by
  have hs : (p+(-((b*p)+w)))*((1+(-b)) : ℝ)⁻¹ = p+(-(w*((1+(-b)) : ℝ)⁻¹)) := by
    field_simp [hc]
    ring
  have h₁ : (((b+(-a))+z)+(-(((b*z)*(a : ℝ)⁻¹)+d)))*((b+(-a)) : ℝ)⁻¹ =
      (1+(-(z*(a : ℝ)⁻¹)))+(-(d*((b+(-a)) : ℝ)⁻¹)) := by
    field_simp [ha,hb]
    ring
  have h₁' : (((a+(-y))+(-((b*p)+w)))*(((b+(-a))+z)+(-(((b*z)*(a : ℝ)⁻¹)+d))))*((b+(-a)) : ℝ)⁻¹ =
      (((a+(-y))+(-((b*p)+w)))*((1+(-(z*(a : ℝ)⁻¹)))+(-(d*((b+(-a)) : ℝ)⁻¹)))) := by
    rw [mul_assoc, h₁]
  have h₂ : (((a+(-y))+(-((b*p)+w)))*((1+(-b))+(((b*z)*(a : ℝ)⁻¹)+d)))*
      ((((a+y)+(-((b*p)+w)))*(2 : ℝ)⁻¹) : ℝ)⁻¹ =
      (2+(-((y*2)*((((a+y)+(-((b*p)+w)))*(2 : ℝ)⁻¹) : ℝ)⁻¹)))*
        ((1+(-b))+(((b*z)*(a : ℝ)⁻¹)+d)) := by
    have aux (t : ℝ) (ne : t ≠ 0) : (2*t-y*2)*t⁻¹ = 2+(-(y*2*t⁻¹)) := by
      field_simp
      ring
    rw [mul_right_comm]
    congr 1
    convert aux _ ht using 2 <;> ring
  unfold simplifiedExpr replayExpr
  rw [hs, h₂, h₁']
#print axioms simplified_eq_replay
end OrderValue
