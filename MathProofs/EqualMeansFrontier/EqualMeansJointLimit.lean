import MathProofs.EqualMeansFrontier.EqualMeansJointTest
namespace OrderValue
open Filter Topology
noncomputable section
theorem equal_ratio_extremizers_joint (cov : BernsteinCover frontierAnalytic frontierUnitBox frontierTensor)
    {n m t : ℕ → ℕ} (X : (i : ℕ) → Law (n i)) (Y : (i : ℕ) → Law (m i)) (Z : (i : ℕ) → Law (t i))
    (mx : ∀ i, mu (X i)=1) (my : ∀ i, mu (Y i)=1) (mz : ∀ i, mu (Z i)=1)
    (xy : ∀ i, stop (X i) 1≤stop (Y i) 1) (yz : ∀ i, stop (Y i) 1≤stop (Z i) 1)
    (lim : Tendsto (fun i => hF (stop (X i)) (stop (Y i)) (stop (Z i))/
      rF (stop (X i)) (stop (Y i)) (stop (Z i))) atTop (𝓝 ((26+8*Real.sqrt 34)/75))) :
    ∀ f : ℝ → ℝ → ℝ → ℝ,
      (∀ s t y z, |f s y z-f t y z|≤|s-t|) →
      (∀ x s t z, |f x s z-f x t z|≤|s-t|) →
      (∀ x y s t, |f x y s-f x y t|≤|s-t|) →
      (∀ x y z, |f x y z|≤1) →
      Tendsto (fun i => jointLawTest (X i) (Y i) (Z i) f) atTop (𝓝 (equalLimitJoint f)) := by
  let ε := fun i => |equalUnitGap (X i) (Y i) (Z i)|
  have H := equal_unit_gap_tendsto_of_ratio X Y Z mx my mz lim
  have C := equal_mean_classification_from_tensor cov
  have small : ∀ᶠ i in atTop, ε i<equalFrontierOutsideMargin :=
    (tendsto_order.1 H).2 _ equalFrontierOutsideMargin_pos
  intro f hx hy hz bounded
  have sm : Tendsto (fun i => Real.sqrt (ε i/3)) atTop (𝓝 0) := by
    simpa using (H.div_const (3:ℝ)).sqrt
  have upper : Tendsto (fun i => 52*ε i+9*Real.sqrt (ε i/3)) atTop (𝓝 0) := by
    simpa using (H.const_mul (52:ℝ)).add (sm.const_mul (9:ℝ))
  have A : Tendsto (fun i => |jointLawTest (X i) (Y i) (Z i) f-equalLimitJoint f|) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    · exact Eventually.of_forall fun _ => abs_nonneg _
    · filter_upwards [small] with i hi
      exact equal_near_optimal_joint C (X i) (Y i) (Z i) (mx i) (my i) (mz i)
        (a:=stop (X i) 1-1) (b:=stop (Y i) 1-1) (c:=stop (Z i) 1-1)
        (by ring) (by ring) (by ring) (sub_le_sub_right (xy i) 1) (sub_le_sub_right (yz i) 1)
        (abs_nonneg _) (le_abs_self _) hi f hx hy hz bounded
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs] using A

#print axioms equal_ratio_extremizers_joint
end
end OrderValue
