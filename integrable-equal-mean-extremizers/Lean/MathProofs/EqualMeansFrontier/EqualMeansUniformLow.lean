import MathProofs.EqualMeansFrontier.EqualMeansMiddleTail
import MathProofs.EqualMeansFrontier.EqualMeansUniformTail
namespace OrderValue
open Filter Topology
noncomputable section

theorem finite_tail_zero {n : ℕ} (X : Law n) {R : ℝ} (h : ∀ i, X.x i≤R) :
    tailMeanAbove X R=0 := by
  unfold tailMeanAbove
  simp only [not_lt_of_ge (h _),if_false,mul_zero,Finset.sum_const_zero]

theorem uniform_tails_of_fixed_tail_limit {n : ℕ → ℕ} (X : (i : ℕ) → Law (n i))
    (lim : Tendsto (fun i => tailMeanAbove (X i) 2) atTop (𝓝 0)) :
    ∀ δ : ℝ, 0<δ → ∃ R : ℝ, ∀ i, tailMeanAbove (X i) R≤δ := by
  intro δ d
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.1 lim).2 δ d)
  let S := ∑ i ∈ Finset.range N, ∑ j : Fin (n i), (X i).x j
  refine ⟨max 2 S,fun i => ?_⟩
  by_cases h : N ≤ i
  · exact (tailMeanAbove_antitone (X i) (le_max_left 2 S)).trans (hN i h).le
  · have hi : i ∈ Finset.range N := Finset.mem_range.mpr (lt_of_not_ge h)
    have H (j : Fin (n i)) : (X i).x j≤max 2 S := by
      have A : (X i).x j≤∑ k : Fin (n i), (X i).x k :=
        Finset.single_le_sum (fun k _ => (X i).xp k) (Finset.mem_univ j)
      have B : (∑ k : Fin (n i), (X i).x k)≤S := by
        unfold S
        exact Finset.single_le_sum (f:=fun k => ∑ j : Fin (n k), (X k).x j) (fun k _ => Finset.sum_nonneg fun j _ => (X k).xp j) hi
      exact A.trans (B.trans (le_max_right _ _))
    rw [finite_tail_zero (X i) H]
    exact d.le

theorem unit_tail_above_two_deviation {n : ℕ} (X : Law n) :
    tailMeanAbove X 2≤2*lawTest X (fun x => |x-1|) := by
  unfold tailMeanAbove lawTest
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ (X.pp j)
  by_cases h : 2<X.x j
  · change (if 2 < X.x j then X.x j else 0)≤2*|X.x j-1|
    rw [if_pos h,abs_of_nonneg (by linarith : 0≤X.x j-1)]
    linarith
  · rw [if_neg h]
    exact mul_nonneg (by norm_num) (abs_nonneg _)

theorem equal_ratio_extremizers_uniform_low
    (cov : BernsteinCover frontierAnalytic frontierUnitBox frontierTensor)
    {n m t : ℕ → ℕ} (X : (i : ℕ) → Law (n i)) (Y : (i : ℕ) → Law (m i)) (Z : (i : ℕ) → Law (t i))
    (mx : ∀ i, mu (X i)=1) (my : ∀ i, mu (Y i)=1) (mz : ∀ i, mu (Z i)=1)
    (xy : ∀ i, stop (X i) 1≤stop (Y i) 1) (yz : ∀ i, stop (Y i) 1≤stop (Z i) 1)
    (lim : Tendsto (fun i => hF (stop (X i)) (stop (Y i)) (stop (Z i))/
      rF (stop (X i)) (stop (Y i)) (stop (Z i))) atTop (𝓝 ((26+8*Real.sqrt 34)/75))) :
    (∀ δ : ℝ, 0<δ → ∃ R : ℝ, ∀ i, tailMeanAbove (X i) R≤δ) ∧
    (∀ δ : ℝ, 0<δ → ∃ R : ℝ, ∀ i, tailMeanAbove (Y i) R≤δ) ∧
    ¬ (∀ δ : ℝ, 0<δ → ∃ R : ℝ, ∀ i, tailMeanAbove (Z i) R≤δ) := by
  have H := (equal_ratio_extremizers_bulk cov X Y Z mx my mz xy yz lim).1
  have upper : Tendsto (fun i => 2*lawTest (X i) (fun x => |x-1|)) atTop (𝓝 0) := by
    simpa using H.const_mul (2:ℝ)
  have tailX : Tendsto (fun i => tailMeanAbove (X i) 2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    · exact Eventually.of_forall fun i => tailMeanAbove_nonneg (X i) 2
    · exact Eventually.of_forall fun i => unit_tail_above_two_deviation (X i)
  exact ⟨uniform_tails_of_fixed_tail_limit X tailX,
    uniform_tails_of_fixed_tail_limit Y (equal_ratio_extremizers_no_middle_escape cov X Y Z mx my mz xy yz lim 2 le_rfl),
    equal_ratio_extremizers_not_uniform_tails cov X Y Z mx my mz xy yz lim⟩

#print axioms finite_tail_zero
#print axioms uniform_tails_of_fixed_tail_limit
#print axioms unit_tail_above_two_deviation
#print axioms equal_ratio_extremizers_uniform_low
end
end OrderValue
