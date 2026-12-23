import MathProofs.OrderValueSharpGlobal.Core.SharpIntervals
namespace SharpIntervals

/-- The common nonnegative case needs only the two extreme products. The
fallback also covers arbitrary endpoint pairs, including reversed intervals. -/
def mulFast (a b : B) : B :=
  if 0 ≤ a.lo && a.lo ≤ a.hi && 0 ≤ b.lo && b.lo ≤ b.hi then
    ⟨(a.lo*b.lo)/Q,OrderValueDyadic.up (a.hi*b.hi) Q⟩
  else mul a b

theorem mulFast_eq (a b : B) : mulFast a b = mul a b := by
  unfold mulFast
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨a0,aa⟩,b0⟩,bb⟩ := h
    have ah := a0.trans aa
    have bh := b0.trans bb
    have l₁ := mul_le_mul_of_nonneg_left bb a0
    have l₂ := mul_le_mul_of_nonneg_right aa b0
    have l₃ := mul_le_mul_of_nonneg_left bb ah
    have h₁ := mul_le_mul_of_nonneg_right aa bh
    simp only [mul,lo4,hi4,min_eq_left l₁,min_eq_left l₃,min_eq_left l₂,
      max_eq_right l₁,max_eq_right l₃,max_eq_right h₁]
  · rfl

theorem mulFast_sound {a b : B} {x y : ℝ} (hx : Inside a x) (hy : Inside b y) :
    Inside (mulFast a b) (x*y) := by rw [mulFast_eq]; exact mul_sound hx hy

#print axioms mulFast_eq
#print axioms mulFast_sound
end SharpIntervals
