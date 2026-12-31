import MathProofs.DecisionStoppingCostMatrixGame

namespace DecisionStoppingPathwiseTransfer
noncomputable section
open Finset
variable {I D S A : Type*} [Fintype I] [LinearOrder I] [Nonempty I]
  [Fintype D] [Nonempty D] [Fintype S] [Nonempty S] [Fintype A]

/-- The public type determines the cost schedule and the first revelation
date. It is drawn independently of the payoff state. -/
def erasureHistory (k : D → I) (j : I) (x y : D × S) : Prop :=
  x.1 = y.1 ∧ (k x.1 ≤ j → x.2 = y.2)

theorem erasureHistory_nested (k : D → I) (i j : I) (x y : D × S)
    (hij : i ≤ j) (H : erasureHistory k j x y) :
    erasureHistory k i x y :=
  ⟨H.1, fun h => H.2 (h.trans hij)⟩

def erasureRule (k : D → I) (oracle : S → A) (i : I) (a : A) (x : D × S) : ℝ := by
  classical
  exact if i = k x.1 ∧ a = oracle x.2 then 1 else 0

theorem erasureRule_adapted (k : D → I) (oracle : S → A) (i : I)
    (a : A) (x y : D × S) (H : erasureHistory k i x y) :
    erasureRule k oracle i a x = erasureRule k oracle i a y := by
  classical
  unfold erasureRule
  by_cases h : i = k x.1
  · have E := H.2 (le_of_eq h.symm)
    simp [h, ← H.1, ← E]
  · simp [h, ← H.1]

theorem erasureRule_mass (k : D → I) (oracle : S → A) (i : I) (x : D × S) :
    stopMass (erasureRule k oracle) i x = if i = k x.1 then 1 else 0 := by
  classical
  unfold stopMass erasureRule
  by_cases h : i = k x.1 <;> simp [h]

theorem erasureRule_feasible (k : D → I) (oracle : S → A) (x : D × S) :
    (∀ i a, 0 ≤ erasureRule k oracle i a x) ∧
      ∑ i, stopMass (erasureRule k oracle) i x = 1 := by
  constructor
  · intro i a; unfold erasureRule; split <;> norm_num
  · simp [erasureRule_mass]

theorem erasureRule_net (k : D → I) (oracle : S → A)
    (u : S → A → ℝ) (M : S → ℝ) (H : ∀ s, u s (oracle s) = M s)
    (c : D → I → ℝ) (x : D × S) :
    adaptiveNet (erasureRule k oracle) (fun x => u x.2) (fun x => c x.1) x =
      M x.2 - c x.1 (k x.1) := by
  classical
  unfold adaptiveNet
  simp_rw [erasureRule_mass]
  have E (i : I) : (∑ a, erasureRule k oracle i a x * u x.2 a) =
      if i = k x.1 then M x.2 else 0 := by
    unfold erasureRule
    by_cases h : i = k x.1
    · simp [h, H]
    · simp [h]
  simp_rw [E]
  rw [sum_sub_distrib]
  simp [ite_mul]

/-- An arbitrary fixed-date randomized action cannot learn the state
before revelation, even when it sees the complete cost type. -/
theorem erasure_fixed_gross_upper (k : D → I) (p : S → ℝ)
    (PN : ∀ s, 0 ≤ p s) (PT : ∑ s, p s = 1)
    (u : S → A → ℝ) (M : S → ℝ) (L : ℝ)
    (U : ∀ s a, u s a ≤ M s)
    (Blind : ∀ a, ∑ s, p s * u s a ≤ (∑ s, p s * M s) - L)
    (Q : I → A → D × S → ℝ)
    (QN : ∀ j a x, 0 ≤ Q j a x) (QT : ∀ j x, ∑ a, Q j a x = 1)
    (QA : ∀ j a x y, erasureHistory k j x y → Q j a x = Q j a y)
    (j : I) (d : D) :
    (∑ s, p s * ∑ a, Q j a (d,s) * u s a) ≤
      (∑ s, p s * M s) - (if j < k d then L else 0) := by
  classical
  by_cases h : j < k d
  · let s0 : S := Classical.choice inferInstance
    have E (a : A) (s : S) : Q j a (d,s) = Q j a (d,s0) :=
      QA j a (d,s) (d,s0) ⟨rfl, fun H => False.elim ((not_le.mpr h) H)⟩
    simp_rw [E]
    simp only [h, if_true]
    calc
      _ = ∑ a, Q j a (d,s0) * ∑ s, p s * u s a := by
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro s _
        ring
      _ ≤ ∑ a, Q j a (d,s0) * ((∑ s,p s*M s)-L) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (Blind a) (QN j a (d,s0))
      _ = _ := by rw [← sum_mul, QT, one_mul]
  · simp [h]
    apply sum_le_sum
    intro s _
    apply mul_le_mul_of_nonneg_left _ (PN s)
    calc
      _ ≤ ∑ a, Q j a (d,s) * M s :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (U s a) (QN j a (d,s))
      _ = M s := by rw [← sum_mul, QT, one_mul]

def blindOracleRule (k : D → I) (oracle : S → A) (a0 : A)
    (j : I) (a : A) (x : D × S) : ℝ := by
  classical
  exact if a = (if k x.1 ≤ j then oracle x.2 else a0) then 1 else 0

theorem blindOracleRule_adapted (k : D → I) (oracle : S → A) (a0 : A)
    (j : I) (a : A) (x y : D × S) (H : erasureHistory k j x y) :
    blindOracleRule k oracle a0 j a x = blindOracleRule k oracle a0 j a y := by
  classical
  unfold blindOracleRule
  by_cases h : k x.1 ≤ j
  · have E := H.2 h
    simp [← H.1, ← E, h]
  · simp [← H.1, h]

theorem blindOracleRule_feasible (k : D → I) (oracle : S → A) (a0 : A)
    (j : I) (x : D × S) :
    (∀ a, 0 ≤ blindOracleRule k oracle a0 j a x) ∧
      ∑ a, blindOracleRule k oracle a0 j a x = 1 := by
  classical
  constructor
  · intro a; unfold blindOracleRule; split_ifs <;> norm_num
  · unfold blindOracleRule; simp

theorem blindOracleRule_exact (k : D → I) (p : S → ℝ)
    (u : S → A → ℝ) (M : S → ℝ) (L : ℝ)
    (oracle : S → A) (a0 : A) (H : ∀ s, u s (oracle s) = M s)
    (Blind : ∑ s, p s * u s a0 = (∑ s, p s * M s) - L)
    (j : I) (d : D) :
    (∑ s, p s * ∑ a, blindOracleRule k oracle a0 j a (d,s) * u s a) =
      (∑ s, p s * M s) - (if j < k d then L else 0) := by
  classical
  unfold blindOracleRule
  by_cases h : j < k d
  · simp [h, not_le.mpr h, Blind]
  · simp [h, le_of_not_gt h, H]

#print axioms erasureRule_adapted
#print axioms erasureRule_feasible
#print axioms erasureRule_net
#print axioms erasure_fixed_gross_upper
#print axioms blindOracleRule_adapted
#print axioms blindOracleRule_feasible
#print axioms blindOracleRule_exact
end
end DecisionStoppingPathwiseTransfer
