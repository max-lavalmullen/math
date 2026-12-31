import MathProofs.DecisionStoppingPathwiseTransfer
namespace DecisionStoppingPathwiseTransfer
noncomputable section
open Finset

/-- Every pathwise nondecreasing cumulative cost between zero and C is
dominated, column by column, by the jump immediately after the stop. -/
theorem bounded_fee_envelope {I : Type*} [LinearOrder I]
    (L C : ℝ) (c : I → ℝ) (N : ∀ i, 0 ≤ c i) (B : ∀ i, c i ≤ C)
    (Mono : Monotone c) (j k : I) :
    lossMatrix L c j k ≤ (if j < k then L else if k < j then C else 0) := by
  unfold lossMatrix
  rcases lt_trichotomy j k with h|h|h
  · simp [h]; linarith [Mono h.le]
  · subst k; simp
  · simp [h, not_lt.mpr h.le]; linarith [B j, N k]

def jumpFee {I : Type*} [LinearOrder I] (C : ℝ) (k j : I) : ℝ :=
  if k < j then C else 0

theorem jumpFee_bounds {I : Type*} [LinearOrder I] (C : ℝ) (H : 0 ≤ C) (k : I) :
    (∀ j, 0 ≤ jumpFee C k j ∧ jumpFee C k j ≤ C) ∧
      Monotone (jumpFee C k) := by
  constructor
  · intro j
    unfold jumpFee
    split <;> simp [H]
  · intro i j h
    unfold jumpFee
    by_cases hi : k < i
    · simp [hi, hi.trans_le h]
    · simp [hi]
      split <;> simp [H]

theorem jumpFee_exact {I : Type*} [LinearOrder I] (L C : ℝ) (j k : I) :
    lossMatrix L (jumpFee C k) j k = if j < k then L else if k < j then C else 0 := by
  unfold lossMatrix jumpFee
  rcases lt_trichotomy j k with h|h|h
  · simp [h, not_lt.mpr h.le]
  · subst k; simp
  · simp [h, not_lt.mpr h.le]

/-- Telescoping identity for geometric date weights. The factor
L*r^k = C*r^(k+1) equalizes adjacent columns. -/
theorem geometric_prefix_balance (L C r : ℝ) (E : L = C*r) (n k : ℕ)
    (H : k ≤ n) :
    L * (∑ j ∈ range k, r^j) + C * (∑ j ∈ range (n+1), if k < j then r^j else 0) =
      C * (∑ j ∈ range (n+1), r^j) - C := by
  induction k with
  | zero =>
    simp only [range_zero, sum_empty, mul_zero, zero_add]
    have S : (∑ j ∈ range (n+1), if 0 < j then r^j else 0) =
        (∑ j ∈ range (n+1), r^j)-1 := by
      have A : (∑ j ∈ range (n+1), r^j) =
          ∑ j ∈ range (n+1), ((if 0 < j then r^j else 0) + (if j=0 then 1 else 0)) := by
        apply sum_congr rfl
        intro j _
        by_cases h : j=0
        · simp [h]
        · simp [h, Nat.pos_of_ne_zero h]
      rw [A,sum_add_distrib]
      simp
    rw [S]
    ring
  | succ k IH =>
    have K : k ≤ n := by omega
    have J : k+1 ∈ range (n+1) := mem_range.mpr (by omega)
    have T : (∑ j ∈ range (n+1), if k < j then r^j else 0) =
        (∑ j ∈ range (n+1), if k+1 < j then r^j else 0) + r^(k+1) := by
      have Z : (∑ j ∈ range (n+1), if j=k+1 then r^j else 0) = r^(k+1) := by simp [J]
      rw [← Z, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rcases lt_trichotomy j (k+1) with h|h|h
      · have z : ¬ k < j := by omega
        simp [z, not_lt.mpr h.le, ne_of_lt h]
      · subst j; simp
      · simp [h, show k < j by omega, ne_of_gt h]
    rw [T] at IH
    rw [sum_range_succ]
    have P := IH K
    rw [pow_succ] at P
    rw [E] at P ⊢
    nlinarith

#print axioms bounded_fee_envelope
#print axioms jumpFee_bounds
#print axioms jumpFee_exact
#print axioms geometric_prefix_balance
end
end DecisionStoppingPathwiseTransfer
