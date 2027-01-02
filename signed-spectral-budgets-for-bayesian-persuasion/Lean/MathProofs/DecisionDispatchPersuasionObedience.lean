import MathProofs.DecisionDispatchPersuasionRegionUpper
namespace DecisionDispatch
open Finset Filter Topology Set
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
/-- A negative affine target charge can be replaced by zero. Every
positive charge then has slope pointing outward from the pooled prior. -/
theorem persuasion_outward_minorants (p q:ℝ) (m:ℕ) (d:ℝ) (hp:0 < p) (hq:0 < q)
    (lo:-1/q≤d) (hi:d≤1/p) (me:Even m) (mp:0 < m) (b y A D:J→ℝ) (bn:∀ j,0≤b j)
    (dom:∀ j t,-p≤t → t≤q → A j*t+D j≤t^m*(1+d*t)):
    ∃ a c:J→ℝ,(∀ j t,-p≤t → t≤q → a j*t+c j≤t^m*(1+d*t)) ∧
      (∀ j t,y j*(t-y j)≥0 → a j*y j+c j≤a j*t+c j) ∧
      (∑ j,b j*(A j*y j+D j))≤∑ j,b j*(a j*y j+c j):=by
  let a(j:J):ℝ:=if 0 < A j*y j+D j then A j else 0
  let c(j:J):ℝ:=if 0 < A j*y j+D j then D j else 0
  have D0(j:J):D j≤0:=by
    have H:=dom j 0 (by linarith) hq.le
    simp [zero_pow (ne_of_gt mp)] at H
    exact H
  refine ⟨a,c,?_,?_,?_⟩
  · intro j t tl tu
    unfold a c
    split_ifs with H
    · exact dom j t tl tu
    · rw [zero_mul,zero_add]
      have tn:0≤t^m:=me.pow_nonneg _
      have dn:0≤1+d*t:=by
        by_cases P:0≤d
        · have L:=mul_le_mul_of_nonneg_left tl P
          have K: d*p≤1:=(le_div_iff₀ hp).mp hi
          nlinarith
        · have L:=mul_le_mul_of_nonpos_left tu (le_of_lt (lt_of_not_ge P))
          have K: -1≤d*q:=(div_le_iff₀ hq).mp lo
          linarith
      exact mul_nonneg tn dn
  · intro j t h
    unfold a c
    split_ifs with H
    · have P:0 < A j*y j:=by linarith [D0 j]
      have Q:0≤A j*(t-y j):=by
        rcases mul_pos_iff.mp P with ⟨ap,yp⟩|⟨an,yn⟩
        · have S:0≤t-y j:=nonneg_of_mul_nonneg_right h yp
          exact mul_nonneg ap.le S
        · have S:t-y j≤0:=nonpos_of_mul_nonneg_right h yn
          exact mul_nonneg_of_nonpos_of_nonpos an.le S
      linarith
    · simp
  · apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (bn j)
    unfold a c
    split_ifs with H
    · exact le_rfl
    · simp;exact le_of_not_gt H
#print axioms persuasion_outward_minorants
end
end DecisionDispatch
