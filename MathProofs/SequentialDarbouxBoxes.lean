import MathProofs.SequentialTensorQuadrature

/-! Upper rectangle enclosures from bounded cells. This avoids high-order
quadrature when there is a generous strict sign margin. -/
open scoped BigOperators
open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 700000

theorem panelPoint_diff_step (a b : ℝ) (n j : ℕ) :
    panelPoint a b n (j+1)-panelPoint a b n j = panelStep a b n := by
  unfold panelPoint
  push_cast
  ring

theorem panelPoint_le_succ {a b : ℝ} (hab : a ≤ b) (n j : ℕ) :
    panelPoint a b n j ≤ panelPoint a b n (j+1) := by
  apply sub_nonneg.mp
  rw [panelPoint_diff_step]
  exact div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)

private theorem one_cell_integral_le {f : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) (h : ∀ x ∈ Icc a b, f x ≤ M) :
    (∫ x in a..b, f x) ≤ (b-a)*M := by
  have hi := intervalIntegral.integral_mono_on hab hf (intervalIntegrable_const (c := M)) h
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using hi

theorem integral_le_darboux {a b : ℝ} {n : ℕ} (hab : a ≤ b) (hn : 0 < n)
    {f : ℝ → ℝ} (hf : ∀ j < n, IntervalIntegrable f volume (panelPoint a b n j) (panelPoint a b n (j+1)))
    (M : ℕ → ℝ)
    (h : ∀ j < n, ∀ x ∈ Icc (panelPoint a b n j) (panelPoint a b n (j+1)), f x ≤ M j) :
    (∫ x in a..b, f x) ≤ panelStep a b n * ∑ j ∈ Finset.range n, M j := by
  have he := intervalIntegral.sum_integral_adjacent_intervals
    (a := panelPoint a b n) (μ := volume) (n := n) hf
  rw [panelPoint_first,panelPoint_last a b hn] at he
  rw [←he,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hj' := Finset.mem_range.mp hj
  simpa only [panelPoint_diff_step] using one_cell_integral_le (panelPoint_le_succ hab n j) (hf j hj') (h j hj')

theorem rectangle_integral_le_darboux {a b c d : ℝ} {n m : ℕ}
    (hab : a ≤ b) (hcd : c ≤ d) (hn : 0 < n) (hm : 0 < m)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) (M : ℕ → ℕ → ℝ)
    (h : ∀ j < n, ∀ k < m, ∀ u ∈ Icc (panelPoint a b n j) (panelPoint a b n (j+1)),
      ∀ z ∈ Icc (panelPoint c d m k) (panelPoint c d m (k+1)), f (u,z) ≤ M j k) :
    (∫ u in a..b, ∫ z in c..d, f (u,z)) ≤
      (panelStep a b n * panelStep c d m) * ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range m, M j k := by
  have hi (u : ℝ) : Continuous (fun z ↦ f (u,z)) := hf.comp (continuous_const.prodMk continuous_id)
  have houter (j : ℕ) : IntervalIntegrable (fun u ↦ ∫ z in c..d, f (u,z)) volume
      (panelPoint a b n j) (panelPoint a b n (j+1)) :=
    intervalIntegrable_iterated_of_continuous (panelPoint_le_succ hab n j) hcd hf
  have hD := integral_le_darboux hab hn (fun j _ ↦ houter j)
    (fun j ↦ panelStep c d m * ∑ k ∈ Finset.range m, M j k)
    (fun j hj u hu ↦ integral_le_darboux hcd hm (fun _ _ ↦ (hi u).intervalIntegrable _ _)
      (M j) (fun k hk z hz ↦ h j hj k hk u hu z hz))
  simpa only [←Finset.mul_sum,mul_assoc] using hD

#print axioms rectangle_integral_le_darboux
end
end MathProofs.SequentialRobustLearning
