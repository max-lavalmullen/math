import MathProofs.EqualMeansFrontier.EqualMeansMiddleLimit
namespace OrderValue
open Filter Topology
noncomputable section
theorem equal_ratio_extremizers_no_middle_escape (cov : BernsteinCover frontierAnalytic frontierUnitBox frontierTensor)
    {n m t : ℕ → ℕ} (X : (i : ℕ) → Law (n i)) (Y : (i : ℕ) → Law (m i)) (Z : (i : ℕ) → Law (t i))
    (mx : ∀ i, mu (X i)=1) (my : ∀ i, mu (Y i)=1) (mz : ∀ i, mu (Z i)=1)
    (xy : ∀ i, stop (X i) 1≤stop (Y i) 1) (yz : ∀ i, stop (Y i) 1≤stop (Z i) 1)
    (lim : Tendsto (fun i => hF (stop (X i)) (stop (Y i)) (stop (Z i))/
      rF (stop (X i)) (stop (Y i)) (stop (Z i))) atTop (𝓝 ((26+8*Real.sqrt 34)/75))) :
    ∀ R : ℝ, 2≤R → Tendsto (fun i => tailMeanAbove (Y i) R) atTop (𝓝 0) := by
  intro R R2
  let f := fun x : ℝ => max 0 (x-3/2)
  have Lip (s t : ℝ) : |f s-f t|≤|s-t| := by
    change |max 0 (s-3/2)-max 0 (t-3/2)|≤|s-t|
    rw [max_comm 0 (s-3/2),max_comm 0 (t-3/2)]
    exact (abs_max_sub_max_le_abs (s-3/2) (t-3/2) 0).trans (by rw [show s-3/2-(t-3/2)=s-t by ring])
  have H := equal_ratio_extremizers_middle cov X Y Z mx my mz xy yz lim f Lip
  have E : f 0=0 := by norm_num [f]
  have F : f (1+equalFrontierC/2)=0 := by
    unfold f
    apply max_eq_left
    linarith [equalFrontier_c_range.2]
  rw [E,F,mul_zero,mul_zero,add_zero] at H
  have upper : Tendsto (fun i => 4*lawTest (Y i) f) atTop (𝓝 0) := by simpa using H.const_mul (4:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall fun i => tailMeanAbove_nonneg (Y i) R
  · exact Eventually.of_forall fun i => by
      unfold tailMeanAbove lawTest
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [mul_left_comm 4]
      apply mul_le_mul_of_nonneg_left _ ((Y i).pp j)
      by_cases W : R<(Y i).x j
      · rw [if_pos W]
        have Q := le_max_right (0:ℝ) ((Y i).x j-3/2)
        change (Y i).x j≤4*max 0 ((Y i).x j-3/2)
        linarith only [Q,W,R2]
      · rw [if_neg W]
        exact mul_nonneg (by norm_num) (le_max_left _ _)

#print axioms equal_ratio_extremizers_no_middle_escape
end
end OrderValue
