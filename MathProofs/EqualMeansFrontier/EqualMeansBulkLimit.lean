import MathProofs.EqualMeansFrontier.EqualMeansBulkLocal
namespace OrderValue
open Filter Topology
noncomputable section

/-- All extremizing sequences for the equal-mean constant have a deterministic
first offer in L1 and the same weak limiting highest-stop offer, in the
bounded-Lipschitz test formulation. Still conditional on the global cover. -/
theorem equal_ratio_extremizers_bulk (cov : BernsteinCover frontierAnalytic frontierUnitBox frontierTensor)
    {n m t : ℕ → ℕ} (X : (i : ℕ) → Law (n i)) (Y : (i : ℕ) → Law (m i)) (Z : (i : ℕ) → Law (t i))
    (mx : ∀ i, mu (X i)=1) (my : ∀ i, mu (Y i)=1) (mz : ∀ i, mu (Z i)=1)
    (xy : ∀ i, stop (X i) 1≤stop (Y i) 1) (yz : ∀ i, stop (Y i) 1≤stop (Z i) 1)
    (lim : Tendsto (fun i => hF (stop (X i)) (stop (Y i)) (stop (Z i))/
      rF (stop (X i)) (stop (Y i)) (stop (Z i))) atTop (𝓝 ((26+8*Real.sqrt 34)/75))) :
    Tendsto (fun i => lawTest (X i) (fun x => |x-1|)) atTop (𝓝 0) ∧
    ∀ x : ℝ → ℝ, (∀ s t, |x s-x t|≤|s-t|) → (∀ s, |x s|≤1) →
      Tendsto (fun i => lawTest (Z i) x) atTop
        (𝓝 (equalFrontierC*x 0+(1-equalFrontierC)*x (1+equalFrontierC/(2+equalFrontierC)/2))) := by
  let ε := fun i => |equalUnitGap (X i) (Y i) (Z i)|
  have H := equal_unit_gap_tendsto_of_ratio X Y Z mx my mz lim
  have C := equal_mean_classification_from_tensor cov
  have small : ∀ᶠ i in atTop, ε i<equalFrontierOutsideMargin :=
    (tendsto_order.1 H).2 _ equalFrontierOutsideMargin_pos
  constructor
  · have upper : Tendsto (fun i => 10*ε i) atTop (𝓝 0) := by simpa using H.const_mul (10:ℝ)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    · exact Eventually.of_forall fun i => Finset.sum_nonneg fun j _ => mul_nonneg ((X i).pp j) (abs_nonneg _)
    · filter_upwards [small] with i hi
      have A := equal_near_optimal_escape C (X i) (Y i) (Z i) (mx i) (my i) (mz i)
        (a:=stop (X i) 1-1) (b:=stop (Y i) 1-1) (c:=stop (Z i) 1-1)
        (by ring) (by ring) (by ring) (sub_le_sub_right (xy i) 1) (sub_le_sub_right (yz i) 1)
        (R:=2) (by norm_num) (le_abs_self _) hi
      rw [unit_abs_deviation (X i) (mx i)]
      linarith only [A.1]
  · intro f hf bounded
    have sm : Tendsto (fun i => Real.sqrt (ε i/3)) atTop (𝓝 0) := by
      simpa using (H.div_const (3:ℝ)).sqrt
    have upper : Tendsto (fun i => 7*ε i+3*Real.sqrt (ε i/3)) atTop (𝓝 0) := by
      simpa using (H.const_mul (7:ℝ)).add (sm.const_mul (3:ℝ))
    let v := equalFrontierC*f 0+(1-equalFrontierC)*f (1+equalFrontierC/(2+equalFrontierC)/2)
    have A : Tendsto (fun i => |lawTest (Z i) f-v|) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
      · exact Eventually.of_forall fun _ => abs_nonneg _
      · filter_upwards [small] with i hi
        exact equal_near_optimal_bulk C (X i) (Y i) (Z i) (mx i) (my i) (mz i)
          (a:=stop (X i) 1-1) (b:=stop (Y i) 1-1) (c:=stop (Z i) 1-1)
          (by ring) (by ring) (by ring) (sub_le_sub_right (xy i) 1) (sub_le_sub_right (yz i) 1)
          (abs_nonneg _) (le_abs_self _) hi f hf bounded
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using A

#print axioms equal_ratio_extremizers_bulk
end
end OrderValue
