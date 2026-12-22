import MathProofs.EqualMeansFrontier.EqualMeansRatioEscape
namespace OrderValue
open Filter Topology
noncomputable section

/-- Uniform integrability in the elementary tail-mean sense is impossible
for any extremizing sequence of the sorted highest-stage offers. -/
theorem equal_ratio_extremizers_not_uniform_tails
    (cov : BernsteinCover frontierAnalytic frontierUnitBox frontierTensor)
    {n m t : ℕ → ℕ} (X : (i : ℕ) → Law (n i)) (Y : (i : ℕ) → Law (m i)) (Z : (i : ℕ) → Law (t i))
    (mx : ∀ i, mu (X i)=1) (my : ∀ i, mu (Y i)=1) (mz : ∀ i, mu (Z i)=1)
    (xy : ∀ i, stop (X i) 1≤stop (Y i) 1) (yz : ∀ i, stop (Y i) 1≤stop (Z i) 1)
    (lim : Tendsto (fun i => hF (stop (X i)) (stop (Y i)) (stop (Z i))/
      rF (stop (X i)) (stop (Y i)) (stop (Z i))) atTop (𝓝 ((26+8*Real.sqrt 34)/75))) :
    ¬ (∀ δ : ℝ, 0<δ → ∃ R : ℝ, ∀ i, tailMeanAbove (Z i) R≤δ) := by
  intro H
  let δ := equalSharpEscapeMass/2
  have pos := equal_sharp_escape_mass_positive
  obtain ⟨R,hR⟩ := H δ (by dsimp [δ]; positivity)
  have L := (equal_ratio_extremizers_escape cov X Y Z mx my mz xy yz lim).1 (max 2 R) (le_max_left _ _)
  rw [←equal_sharp_escape_mass_closed] at L
  have bound (i : ℕ) : tailMeanAbove (Z i) (max 2 R)≤δ :=
    (tailMeanAbove_antitone (Z i) (le_max_right _ _)).trans (hR i)
  have E := (tendsto_order.1 L).1 δ (by dsimp [δ]; linarith)
  have E' : ∀ᶠ i in atTop, False := E.mono fun i h => (not_lt_of_ge (bound i)) h
  obtain ⟨_,h⟩ := E'.exists
  exact h

#print axioms equal_ratio_extremizers_not_uniform_tails
end
end OrderValue
