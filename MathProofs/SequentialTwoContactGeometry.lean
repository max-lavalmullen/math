import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

/-! Strict decrease near the boundary and strict concavity near the
interior contact leave no room for another maximizing strength. -/
open Set
namespace MathProofs.SequentialRobustLearning

theorem unique_maximizer_on_strictConcave {s : Set ℝ} {f : ℝ → ℝ} {L x y : ℝ}
    (hs : StrictConcaveOn ℝ s f)
    (hub : ∀ z ∈ s, f z ≤ L) (hx : x ∈ s) (hy : y ∈ s)
    (hfx : f x = L) (hfy : f y = L) : x = y := by
  by_contra hne
  have hα : (0:ℝ) < 1/2 := by norm_num
  have hαβ : (1/2:ℝ)+1/2 = 1 := by norm_num
  have hz := hs.1 hx hy hα.le hα.le hαβ
  have hlt := hs.2 hx hy hne hα hα hαβ
  have hi := hub _ hz
  rw [hfx,hfy] at hlt
  simp only [smul_eq_mul] at hlt hi
  linarith only [hlt,hi]

theorem boundary_interior_contacts {f : ℝ → ℝ} {V d l r : ℝ}
    (hd : 0 ≤ d)
    (hdec : StrictAntiOn f (Icc 0 d)) (hconc : StrictConcaveOn ℝ (Icc l r) f)
    (hV₀ : f 0 ≤ V) (hVR : ∀ z ∈ Icc l r, f z ≤ V)
    (hLoc : ∀ a ≥ 0, f a = V → a ∈ Icc 0 d ∪ Icc l r) :
    (∀ a ≥ 0, f a = V → a = 0) ∨
      (∃! q, q ∈ Icc l r ∧ f q = V ∧ ∀ a ≥ 0, f a = V → a = 0 ∨ a = q) := by
  have hBoundary {a : ℝ} (ha : a ∈ Icc 0 d) (h : f a = V) : a = 0 := by
    by_contra hne
    have ha0 := lt_of_le_of_ne ha.1 (Ne.symm hne)
    have h' := hdec (show 0 ∈ Icc (0:ℝ) d from ⟨le_rfl,hd⟩) ha ha0
    rw [h] at h'
    exact (not_lt_of_ge hV₀) h'
  by_cases hex : ∃ q ∈ Icc l r, f q = V
  · obtain ⟨q,hq,hf⟩ := hex
    right
    refine ⟨q,⟨hq,hf,?_⟩,?_⟩
    · intro a ha h
      rcases hLoc a ha h with hL|hR
      · exact Or.inl (hBoundary hL h)
      · exact Or.inr (unique_maximizer_on_strictConcave hconc hVR hR hq h hf)
    · intro z hz
      exact unique_maximizer_on_strictConcave hconc hVR hz.1 hq hz.2.1 hf
  · left
    intro a ha h
    rcases hLoc a ha h with hL|hR
    · exact hBoundary hL h
    · exact (hex ⟨a,hR,h⟩).elim

#print axioms boundary_interior_contacts
end MathProofs.SequentialRobustLearning
