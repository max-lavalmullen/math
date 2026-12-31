import Mathlib.Tactic

namespace DecisionStoppingPathwiseTransfer
noncomputable section
open Finset
variable {I A X : Type*} [Fintype I] [LinearOrder I] [Fintype A]

def stopMass (W : I → A → X → ℝ) (i : I) (x : X) : ℝ :=
  ∑ a, W i a x

/-- At a precommitted date, emulate earlier stops, otherwise use the
same blind fallback. This rule does not depend on nature's law. -/
def dateRule (W : I → A → X → ℝ) (b : A → ℝ) (j : I) (a : A) (x : X) : ℝ :=
  (∑ i, if i ≤ j then W i a x else 0) +
    (1 - ∑ i, if i ≤ j then stopMass W i x else 0) * b a

theorem stopMass_nonneg (W : I → A → X → ℝ)
    (H : ∀ i a x, 0 ≤ W i a x) (i : I) (x : X) : 0 ≤ stopMass W i x :=
  sum_nonneg fun a _ => H i a x

theorem remaining_mass (W : I → A → X → ℝ) (x : X) (j : I)
    (T : ∑ i, stopMass W i x = 1) :
    1 - ∑ i, (if i ≤ j then stopMass W i x else 0) =
      ∑ i, (if j < i then stopMass W i x else 0) := by
  rw [← T, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i ≤ j
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

theorem dateRule_expand (W : I → A → X → ℝ) (b : A → ℝ) (j : I) (a : A) (x : X)
    (T : ∑ i, stopMass W i x = 1) :
    dateRule W b j a x = ∑ i, if i ≤ j then W i a x else stopMass W i x * b a := by
  rw [dateRule, remaining_mass W x j T, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i ≤ j
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

theorem dateRule_feasible (W : I → A → X → ℝ) (b : A → ℝ)
    (H : ∀ i a x, 0 ≤ W i a x) (B : ∀ a, 0 ≤ b a)
    (BT : ∑ a, b a = 1) (T : ∀ x, ∑ i, stopMass W i x = 1) (j : I) (x : X) :
    (∀ a, 0 ≤ dateRule W b j a x) ∧ ∑ a, dateRule W b j a x = 1 := by
  constructor
  · intro a
    rw [dateRule_expand W b j a x (T x)]
    apply sum_nonneg
    intro i _
    split_ifs
    · exact H i a x
    · exact mul_nonneg (stopMass_nonneg W H i x) (B a)
  · simp_rw [dateRule_expand W b j _ x (T x)]
    rw [sum_comm]
    calc
      _ = ∑ i, stopMass W i x := by
        apply sum_congr rfl
        intro i _
        by_cases h : i ≤ j
        · simp [h, stopMass]
        · simp [h, ← mul_sum, BT]
      _ = 1 := T x

/-- If observations are represented by nested equality relations, each
transferred date rule uses only the history at its selected date. -/
theorem dateRule_history (W : I → A → X → ℝ) (b : A → ℝ)
    (E : I → X → X → Prop)
    (nested : ∀ i j x y, i ≤ j → E j x y → E i x y)
    (adapted : ∀ i a x y, E i x y → W i a x = W i a y)
    (j : I) (a : A) (x y : X) (h : E j x y) :
    dateRule W b j a x = dateRule W b j a y := by
  unfold dateRule
  have H : (∑ i, if i ≤ j then W i a x else 0) = ∑ i, if i ≤ j then W i a y else 0 := by
    apply sum_congr rfl
    intro i _
    by_cases hi : i ≤ j
    · simp [hi, adapted i a x y (nested i j x y hi h)]
    · simp [hi]
  have G : (∑ i, if i ≤ j then stopMass W i x else 0) =
      ∑ i, if i ≤ j then stopMass W i y else 0 := by
    apply sum_congr rfl
    intro i _
    by_cases hi : i ≤ j
    · simp [hi, stopMass, adapted i _ x y (nested i j x y hi h)]
    · simp [hi]
  rw [H,G]

def adaptiveNet (W : I → A → X → ℝ) (u : X → A → ℝ) (c : X → I → ℝ) (x : X) : ℝ :=
  ∑ i, ((∑ a, W i a x * u x a) - stopMass W i x * c x i)

def fixedNet (W : I → A → X → ℝ) (b : A → ℝ) (u : X → A → ℝ)
    (c : X → I → ℝ) (j : I) (x : X) : ℝ :=
  (∑ a, dateRule W b j a x * u x a) - c x j

def lossMatrix (L : ℝ) (c : I → ℝ) (j i : I) : ℝ :=
  (if j < i then L else 0) + c j - c i

theorem fixedNet_expand (W : I → A → X → ℝ) (b : A → ℝ) (u : X → A → ℝ)
    (c : X → I → ℝ) (j : I) (x : X) (T : ∑ i, stopMass W i x = 1) :
    fixedNet W b u c j x = ∑ i,
      ((if i ≤ j then ∑ a, W i a x * u x a
        else stopMass W i x * ∑ a, b a * u x a) - stopMass W i x * c x j) := by
  unfold fixedNet
  simp_rw [dateRule_expand W b j _ x T, sum_mul]
  rw [sum_comm, sum_sub_distrib, ← sum_mul, T, one_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : i ≤ j
  · simp [h]
  · simp only [h, if_false]
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    ring

/-- Pointwise comparison (including random cumulative costs). No Bayes
conditioning or ambiguity-set convexity is used. -/
theorem pointwise_transfer (W : I → A → X → ℝ) (b : A → ℝ) (u : X → A → ℝ)
    (c : X → I → ℝ) (L : ℝ) (M : X → ℝ)
    (H : ∀ i a x, 0 ≤ W i a x) (T : ∀ x, ∑ i, stopMass W i x = 1)
    (U : ∀ x a, u x a ≤ M x) (B : ∀ x, M x - L ≤ ∑ a, b a * u x a)
    (j : I) (x : X) :
    adaptiveNet W u c x - fixedNet W b u c j x ≤
      ∑ i, stopMass W i x * lossMatrix L (c x) j i := by
  rw [adaptiveNet, fixedNet_expand W b u c j x (T x), ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : i ≤ j
  · simp [h, lossMatrix, not_lt.mpr h]
    ring_nf
    exact le_refl _
  · have Hsum : (∑ a, W i a x * u x a) ≤ stopMass W i x * M x := by
      unfold stopMass
      rw [sum_mul]
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (U x a) (H i a x)
    have hb := mul_le_mul_of_nonneg_left (B x) (stopMass_nonneg W H i x)
    simp only [h, if_false, lossMatrix, lt_of_not_ge h, if_true]
    linarith

/-- Any date lottery controlling the column losses simultaneously
transfers every adaptive policy on every trajectory. -/
theorem lottery_transfer (W : I → A → X → ℝ) (b : A → ℝ) (u : X → A → ℝ)
    (c : X → I → ℝ) (L : ℝ) (M : X → ℝ)
    (H : ∀ i a x, 0 ≤ W i a x) (T : ∀ x, ∑ i, stopMass W i x = 1)
    (U : ∀ x a, u x a ≤ M x) (B : ∀ x, M x - L ≤ ∑ a, b a * u x a)
    (α : I → ℝ) (AN : ∀ j, 0 ≤ α j) (AT : ∑ j, α j = 1) (g : ℝ)
    (G : ∀ x i, ∑ j, α j * lossMatrix L (c x) j i ≤ g) (x : X) :
    adaptiveNet W u c x - ∑ j, α j * fixedNet W b u c j x ≤ g := by
  calc
    _ = ∑ j, α j * (adaptiveNet W u c x - fixedNet W b u c j x) := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, AT, one_mul]
    _ ≤ ∑ j, α j * ∑ i, stopMass W i x * lossMatrix L (c x) j i :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pointwise_transfer W b u c L M H T U B j x) (AN j)
    _ = ∑ i, stopMass W i x * ∑ j, α j * lossMatrix L (c x) j i := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ i, stopMass W i x * g :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (G x i) (stopMass_nonneg W H i x)
    _ = g := by rw [← sum_mul, T x, one_mul]

#print axioms dateRule_feasible
#print axioms dateRule_history
#print axioms pointwise_transfer
#print axioms lottery_transfer
end
end DecisionStoppingPathwiseTransfer
