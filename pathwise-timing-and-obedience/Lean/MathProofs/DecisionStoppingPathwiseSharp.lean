import MathProofs.DecisionStoppingPathwiseErasure
namespace DecisionStoppingPathwiseTransfer
noncomputable section
open Finset
variable {I D S A : Type*} [Fintype I] [LinearOrder I] [Nonempty I]
  [Fintype D] [Nonempty D] [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]

/-- If actual trajectory costs and stopping dates are among the matrix
columns, the pathwise transfer works simultaneously for every law. -/
theorem schedule_family_transfer {X : Type*} [Fintype X]
    (W : I → A → X → ℝ) (b : A → ℝ) (u : X → A → ℝ) (c : X → I → ℝ)
    (C : D → I → ℝ) (k : D → I) (L : ℝ) (M : X → ℝ)
    (H : ∀ i a x, 0 ≤ W i a x) (T : ∀ x, ∑ i, stopMass W i x = 1)
    (U : ∀ x a, u x a ≤ M x) (B : ∀ x, M x - L ≤ ∑ a, b a * u x a)
    (α : I → ℝ) (AN : ∀ j, 0 ≤ α j) (AT : ∑ j, α j = 1) (g : ℝ)
    (G : ∀ d, ∑ j, α j * lossMatrix L (C d) j (k d) ≤ g)
    (Cover : ∀ x i, ∃ d, c x = C d ∧ i = k d)
    (P : X → ℝ) (PN : ∀ x, 0 ≤ P x) (PT : ∑ x, P x = 1) :
    (∑ x, P x * adaptiveNet W u c x) -
      (∑ x, P x * ∑ j, α j * fixedNet W b u c j x) ≤ g := by
  have G' (x : X) (i : I) : ∑ j, α j * lossMatrix L (c x) j i ≤ g := by
    obtain ⟨d, E, F⟩ := Cover x i
    rw [E,F]
    exact G d
  simp_rw [← sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ x, P x * g := sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (lottery_transfer W b u c L M H T U B α AN AT g G' x) (PN x)
    _ = g := by rw [← sum_mul, PT, one_mul]

/-- The same matrix's dual law realizes the gap in a finite information
experiment, with ordinary state revelation and the exact same fees. -/
theorem erasure_exact_gap (k : D → I) (c : D → I → ℝ)
    (p : S → ℝ) (PN : ∀ s, 0 ≤ p s) (PT : ∑ s, p s = 1)
    (u : S → A → ℝ) (M : S → ℝ) (L : ℝ)
    (U : ∀ s a, u s a ≤ M s)
    (Blind : ∀ a, ∑ s, p s * u s a ≤ (∑ s, p s * M s) - L)
    (oracle : S → A) (Oracle : ∀ s, u s (oracle s) = M s)
    (q : D → ℝ) (QN : ∀ d, 0 ≤ q d) (QT : ∑ d, q d = 1) (g : ℝ)
    (G : ∀ j, g ≤ ∑ d, q d * lossMatrix L (c d) j (k d))
    (α : I → ℝ) (AN : ∀ j, 0 ≤ α j) (AT : ∑ j, α j = 1)
    (Q : I → A → D × S → ℝ) (AQ : ∀ j a x, 0 ≤ Q j a x)
    (TQ : ∀ j x, ∑ a, Q j a x = 1)
    (HQ : ∀ j a x y, erasureHistory k j x y → Q j a x = Q j a y) :
    g ≤ (∑ d, q d * ∑ s, p s *
        adaptiveNet (erasureRule k oracle) (fun x => u x.2) (fun x => c x.1) (d,s)) -
      ∑ j, α j * ∑ d, q d *
        ((∑ s, p s * ∑ a, Q j a (d,s) * u s a) - c d j) := by
  let F : ℝ := ∑ s, p s * M s
  have W (d : D) : (∑ s, p s *
      adaptiveNet (erasureRule k oracle) (fun x => u x.2) (fun x => c x.1) (d,s)) =
      F - c d (k d) := by
    simp_rw [erasureRule_net k oracle u M Oracle c, mul_sub, sum_sub_distrib, ← sum_mul, PT, one_mul]
    rfl
  simp_rw [W]
  have H (j : I) : (∑ d, q d * ((∑ s, p s * ∑ a, Q j a (d,s) * u s a) - c d j)) ≤
      (∑ d, q d * (F - c d (k d))) - g := by
    have E : (∑ d, q d * ((∑ s, p s * ∑ a, Q j a (d,s) * u s a) - c d j)) ≤
        ∑ d, q d * (F - (if j < k d then L else 0) - c d j) := by
      apply sum_le_sum
      intro d _
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right
        (erasure_fixed_gross_upper k p PN PT u M L U Blind Q AQ TQ HQ j d) _) (QN d)
    apply E.trans
    have K : (∑ d, q d * (F - (if j < k d then L else 0) - c d j)) =
        (∑ d, q d * (F - c d (k d))) - ∑ d, q d * lossMatrix L (c d) j (k d) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro d _
      unfold lossMatrix
      ring
    rw [K]
    linarith [G j]
  have E : (∑ j, α j * ∑ d, q d *
        ((∑ s, p s * ∑ a, Q j a (d,s) * u s a) - c d j)) ≤
      (∑ d, q d * (F - c d (k d))) - g := by
    calc
      _ ≤ ∑ j, α j * ((∑ d, q d * (F - c d (k d))) - g) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (H j) (AN j)
      _ = _ := by rw [← sum_mul, AT, one_mul]
  linarith

#print axioms schedule_family_transfer
#print axioms erasure_exact_gap
end
end DecisionStoppingPathwiseTransfer
