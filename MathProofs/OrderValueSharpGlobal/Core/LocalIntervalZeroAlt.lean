import MathProofs.OrderValueSharpGlobal.Core.LocalIntervalExpr
namespace OrderValue

theorem replayExpr_zero_alt {a b k : ℝ} (ha : 0 < a) (hb : a < b) (hc : b < 1) (hk : 0 ≤ k) :
    replayExpr a b k 0 0 0 0 0 =
      (9*a^2*k - 16*a^2 - 2*a*k + 16*a - 24*k)/(4*(2-a)) := by
  have H := baseline_blend_identity (a := a) (b := b) (k := k) (by linarith) hk
  dsimp only at H
  rw [replayExpr_parts]
  simp only [mul_zero, zero_mul, zero_add, add_zero, sub_zero, sub_self, zero_div, mul_one]
  have h1 : (a : ℝ)*(b-a)/(b-a)=a := mul_div_cancel_right₀ _ (sub_ne_zero.mpr hb.ne')
  have h2 : (a : ℝ)*(1-b)/(a/2)=2*(1-b) := by field_simp [ha.ne']; ring
  rw [h1,h2]
  simp only [div_eq_mul_inv] at H ⊢
  convert H using 1 <;> ring
#print axioms replayExpr_zero_alt
end OrderValue
