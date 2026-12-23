import MathProofs.OrderValueSharpGlobal.Core.LocalIntervalBase

namespace OrderValue
set_option maxHeartbeats 3000000

/-- Readable form of the generated expression. -/
theorem replayExpr_parts (a b k p w y z d : ℝ) :
    let x := b*p+w
    let V := b*z/a+d
    let s := (p-x)/(1-b)
    let t₂ := (a-p+z)/2
    let t₃ := (a+y-x)/2
    let e := k*(1-s)/2-s
    let C := (a-p-z-e*t₂)*(b-a+y)/(1-a+t₂)-k*(2+a-p+t₂)-e*V
    let F₁ := C+(a-y-x)*(b-a+z-V)/(b-a)-k
    let F₂ := C+(a-y-x)*(1-b+V)/t₃-k*(b+t₃)
    let A := (a-k/2*(a/2))/(1-a+a/2)
    let τ := 1-A/(2+k)
    replayExpr a b k p w y z d = τ*F₁+(1-τ)*F₂ := by
  simp only [replayExpr,sub_eq_add_neg,div_eq_mul_inv]
  ring

theorem retention_from_difference {R H k : ℝ} (hk : 0 ≤ k)
    (h : 12*(R-H) - k*(3*H) ≤ 0) :
    (4/(4+k))*R ≤ H := by
  have h' : 4*R ≤ H*(4+k) := by linarith only [h]
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by linarith : 0 < 4+k)).mpr h'

#print axioms replayExpr_parts
#print axioms retention_from_difference
end OrderValue
