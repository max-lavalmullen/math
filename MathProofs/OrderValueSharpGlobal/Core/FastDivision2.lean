import MathProofs.OrderValueSharpGlobal.Core.SharpIntervals
namespace SharpIntervals

/-- With positive denominators, monotonicity in the numerator removes half the divisions. -/
def divFast (a b : B) : B :=
  if a.lo ≤ a.hi && 0 < b.lo && 0 < b.hi then
    ⟨min ((a.lo*Q)/b.lo) ((a.lo*Q)/b.hi),
      max (OrderValueDyadic.up (a.hi*Q) b.lo) (OrderValueDyadic.up (a.hi*Q) b.hi)⟩
  else div a b

theorem divFast_eq (a b : B) : divFast a b = div a b := by
  unfold divFast
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha,hl⟩,hh⟩ := h
    have H := mul_le_mul_of_nonneg_right ha qpos_int.le
    have l₀ : (a.lo*Q)/b.lo ≤ (a.hi*Q)/b.lo := Int.ediv_le_ediv hl H
    have l₁ : (a.lo*Q)/b.hi ≤ (a.hi*Q)/b.hi := Int.ediv_le_ediv hh H
    have u₀ : OrderValueDyadic.up (a.lo*Q) b.lo ≤ OrderValueDyadic.up (a.hi*Q) b.lo := neg_le_neg (Int.ediv_le_ediv hl (neg_le_neg H))
    have u₁ : OrderValueDyadic.up (a.lo*Q) b.hi ≤ OrderValueDyadic.up (a.hi*Q) b.hi := neg_le_neg (Int.ediv_le_ediv hh (neg_le_neg H))
    unfold div lo4 hi4
    rw [min_eq_left (min_le_min l₀ l₁),max_eq_right (max_le_max u₀ u₁)]
  · rfl

#print axioms divFast_eq
end SharpIntervals
