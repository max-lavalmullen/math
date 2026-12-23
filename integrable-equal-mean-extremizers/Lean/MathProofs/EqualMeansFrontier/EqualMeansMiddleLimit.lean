import MathProofs.EqualMeansFrontier.EqualMeansMiddleLocal
namespace OrderValue
open Filter Topology
noncomputable section
theorem equal_ratio_extremizers_middle (cov : BernsteinCover frontierAnalytic frontierUnitBox frontierTensor)
    {n m t : ℕ → ℕ} (X : (i : ℕ) → Law (n i)) (Y : (i : ℕ) → Law (m i)) (Z : (i : ℕ) → Law (t i))
    (mx : ∀ i, mu (X i)=1) (my : ∀ i, mu (Y i)=1) (mz : ∀ i, mu (Z i)=1)
    (xy : ∀ i, stop (X i) 1≤stop (Y i) 1) (yz : ∀ i, stop (Y i) 1≤stop (Z i) 1)
    (lim : Tendsto (fun i => hF (stop (X i)) (stop (Y i)) (stop (Z i))/
      rF (stop (X i)) (stop (Y i)) (stop (Z i))) atTop (𝓝 ((26+8*Real.sqrt 34)/75))) :
    ∀ f : ℝ → ℝ, (∀ s t, |f s-f t|≤|s-t|) →
      Tendsto (fun i => lawTest (Y i) f) atTop
        (𝓝 (equalFrontierC/(2+equalFrontierC)*f 0+(1-equalFrontierC/(2+equalFrontierC))*f (1+equalFrontierC/2))) := by
  let ε := fun i => |equalUnitGap (X i) (Y i) (Z i)|
  have H := equal_unit_gap_tendsto_of_ratio X Y Z mx my mz lim
  have C := equal_mean_classification_from_tensor cov
  have small : ∀ᶠ i in atTop, ε i<equalFrontierOutsideMargin :=
    (tendsto_order.1 H).2 _ equalFrontierOutsideMargin_pos
  intro f hf
  have sm : Tendsto (fun i => Real.sqrt (ε i/3)) atTop (𝓝 0) := by
    simpa using (H.div_const (3:ℝ)).sqrt
  have upper : Tendsto (fun i => 35*ε i+6*Real.sqrt (ε i/3)) atTop (𝓝 0) := by
    simpa using (H.const_mul (35:ℝ)).add (sm.const_mul (6:ℝ))
  let v := equalFrontierC/(2+equalFrontierC)*f 0+(1-equalFrontierC/(2+equalFrontierC))*f (1+equalFrontierC/2)
  have A : Tendsto (fun i => |lawTest (Y i) f-v|) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    · exact Eventually.of_forall fun _ => abs_nonneg _
    · filter_upwards [small] with i hi
      exact equal_near_optimal_middle C (X i) (Y i) (Z i) (mx i) (my i) (mz i)
        (a:=stop (X i) 1-1) (b:=stop (Y i) 1-1) (c:=stop (Z i) 1-1)
        (by ring) (by ring) (by ring) (sub_le_sub_right (xy i) 1) (sub_le_sub_right (yz i) 1)
        (abs_nonneg _) (le_abs_self _) hi f hf
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs] using A

#print axioms equal_ratio_extremizers_middle
end
end OrderValue
