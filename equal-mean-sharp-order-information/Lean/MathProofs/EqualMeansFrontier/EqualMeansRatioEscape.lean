import MathProofs.EqualMeansFrontier.EqualMeansRatioGap
namespace OrderValue
open Filter Topology
noncomputable section

/-- All extremizing sequences for the equal-mean retention constant, after
sorting the offers by their one-stop values, lose exactly this mean above
each fixed cutoff at least two, while that tail's probability vanishes.
The remaining hypothesis is the global Bernstein cover. -/
theorem equal_ratio_extremizers_escape (cov : BernsteinCover frontierAnalytic frontierUnitBox frontierTensor)
    {n m t : ℕ → ℕ} (X : (i : ℕ) → Law (n i)) (Y : (i : ℕ) → Law (m i)) (Z : (i : ℕ) → Law (t i))
    (mx : ∀ i, mu (X i)=1) (my : ∀ i, mu (Y i)=1) (mz : ∀ i, mu (Z i)=1)
    (xy : ∀ i, stop (X i) 1≤stop (Y i) 1) (yz : ∀ i, stop (Y i) 1≤stop (Z i) 1)
    (lim : Tendsto (fun i => hF (stop (X i)) (stop (Y i)) (stop (Z i))/
      rF (stop (X i)) (stop (Y i)) (stop (Z i))) atTop (𝓝 ((26+8*Real.sqrt 34)/75))) :
    (∀ R : ℝ, 2≤R → Tendsto (fun i => tailMeanAbove (Z i) R) atTop (𝓝 ((19-2*Real.sqrt 34)/10))) ∧
      Tendsto (fun i => tailProbability (Z i) (stop (Y i) 1)) atTop (𝓝 0) := by
  let ε := fun i => |equalUnitGap (X i) (Y i) (Z i)|
  have H := equal_unit_gap_tendsto_of_ratio X Y Z mx my mz lim
  have C := equal_mean_classification_from_tensor cov
  constructor
  · intro R R2
    rw [←equal_sharp_escape_mass_closed]
    exact equal_sharp_escape_tendsto C X Y Z mx my mz xy yz ε (fun _ => abs_nonneg _) H
      (fun _ => le_abs_self _) R2
  · exact equal_sharp_tail_probability_tendsto C X Y Z mx my mz xy yz ε (fun _ => abs_nonneg _) H
      (fun _ => le_abs_self _)

#print axioms equal_ratio_extremizers_escape
end
end OrderValue
