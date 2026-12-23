import MathProofs.SequentialLongCurvatureCriterionW44
open Set
namespace MathProofs.SequentialRobustLearning

theorem Icc_from_ordered_slabs_w45 {T : ℕ → ℝ} {n : ℕ} {P : ℝ → Prop}
    (hn : 0 < n) (hmono : ∀ j < n, T j ≤ T (j+1))
    (hslab : ∀ j < n, ∀ x ∈ Icc (T j) (T (j+1)), P x) :
    ∀ x ∈ Icc (T 0) (T n), P x := by
  have h (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
      ∀ x ∈ Icc (T 0) (T k), P x := by
    induction k with
    | zero => omega
    | succ j ih =>
      intro x hx
      by_cases hj : j = 0
      · subst j
        exact hslab 0 hn x hx
      · by_cases hle : x ≤ T j
        · exact ih (by omega) (by omega) x ⟨hx.1,hle⟩
        · exact hslab j (by omega) x ⟨(le_of_not_ge hle),hx.2⟩
  exact h n hn le_rfl

theorem original_global_curvature_of_slabs_w45 {T : ℕ → ℝ} {n : ℕ}
    (hn : 0 < n) (hmono : ∀ j < n, T j ≤ T (j+1))
    (hstart : T 0 = (18:ℝ)/10) (hstop : T n = (27:ℝ)/10)
    (hslab : ∀ j < n, ∀ a ∈ Icc (T j) (T (j+1)),
       ∀ b ∈ Icc (2211/1000:ℝ) (2212/1000), ∀ w ∈ Icc (47865/100000:ℝ) (47877/100000),
       integratedSaddleJet 2 a b w < -(527:ℝ)/10^5) :
    ∀ a ∈ Icc ((18:ℝ)/10) (27/10), ∀ b ∈ Icc (2211/1000:ℝ) (2212/1000),
      ∀ w ∈ Icc (47865/100000:ℝ) (47877/100000),
      integratedSaddleJet 2 a b w < -(527:ℝ)/10^5 := by
  have h := Icc_from_ordered_slabs_w45 hn hmono hslab
  simpa only [hstart,hstop] using h

#print axioms original_global_curvature_of_slabs_w45
end MathProofs.SequentialRobustLearning
