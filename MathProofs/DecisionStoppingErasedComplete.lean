import MathProofs.DecisionStoppingErasedEdge
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice
noncomputable section
/-- Exact minimax loss for arbitrary positive early/late costs, a common finite
seed, exogenous erasure, and at most N message symbols. -/
theorem exact_erased_timing (a b p : ℝ) (A : 0 < a) (B : 0 < b) (P : 0≤p) (PU : p≤1)
    (n m : ℕ) (MN : m≤n) :
    let c:=min a b
    let r:=max a b/c
    (m=0 → GeneralErasedExact a b p n m (c*(1-1/geoPrefix r (n+1))))∧
    (m=n → GeneralErasedExact a b p n m (c*(1-(p+(1-p)/geoPrefix r (n+1)))))∧
    (0 < m → m < n → p*geoPrefix r (n+1-m)≤1 →
        GeneralErasedExact a b p n m (c*(1-lowGain r p m (n+1-m))))∧
    (0 < m → m < n → 1≤p*geoPrefix r (n+1-m) → ∃ d≤n-m,
        GeneralErasedExact a b p n m (c*(1-weightedGain r p (m+1) (n+1-d) d))∧
        ∀ e≤n-m,weightedGain r p (m+1) (n+1-d) d≤weightedGain r p (m+1) (n+1-e) e) := by
  dsimp only
  let c:=min a b
  let r:=max a b/c
  have C : 0 < c := lt_min A B
  have R : 1≤r := by
    unfold r;apply (le_div_iff₀ C).2;rw [one_mul];exact (min_le_left _ _).trans (le_max_left _ _)
  refine ⟨fun E=>?_,fun E=>?_,fun M LT H=>?_,fun M LT H=>?_⟩
  · subst m
    exact erased_exact_unnormalize a b p A B n 0 _ (erased_one_message_exact r p R P PU n)
  · subst m
    exact erased_exact_unnormalize a b p A B n n _ (erased_full_book_all_p r p R P PU n)
  · exact erased_exact_unnormalize a b p A B n m _ ((erased_interior_all_p r p R P PU n m M LT).1 H)
  · obtain ⟨d,HD,V,MM⟩ := (erased_interior_all_p r p R P PU n m M LT).2 H
    exact ⟨d,HD,erased_exact_unnormalize a b p A B n m _ V,MM⟩

#print axioms exact_erased_timing
end
end DecisionStoppingErasedAdvice
