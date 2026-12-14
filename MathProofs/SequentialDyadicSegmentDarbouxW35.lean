import MathProofs.SequentialDyadicVariableGrid
import MathProofs.SequentialDyadicDarboux
import MathProofs.SequentialDyadicNearZeroGrid

/-! A signed compact-rectangle certificate with a variable observation
cutoff. Any checked box evaluator can supply the cells. -/
open scoped BigOperators
open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1700000


private theorem segment_list_range_sum (m : ℕ) (G : ℕ → ℝ) :
    ((List.range m).map G).sum = ∑ k ∈ Finset.range m, G k := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem segmentDarboux_jet_upper (i : Fin 3) (negative : Bool)
    {a b w L Z : ℝ} {n m : ℕ} (cells : ℕ → ℕ → Option DyadicBox) (R : ℕ → DyadicBox)
    (hn : 0 < n) (hm : 0 < m) (hw : w ∈ Ioo 0 1)
    (hZ : L ≤ Z)
    (hc : ∀ j < n, ∀ k < m, ∀ u ∈ Icc (panelPoint 0 1 n j) (panelPoint 0 1 n (j+1)),
      ∀ z ∈ Icc (panelPoint L Z m k) (panelPoint L Z m (k+1)), ∀ D,
        cells j k = some D → D.Holds
          (variableSign negative (realAppendixKernel ⟨i.val,by omega⟩ a b w u z)))
    (hr : ∀ j < n, sumBoxes (cells j) (List.range m) = some (R j)) :
    (∫ u in (0:ℝ)..1, ∫ z in L..Z,
      variableSign negative (realAppendixKernel ⟨i.val,by omega⟩ a b w u z)) ≤
      (panelStep 0 1 n * panelStep L Z m)*(∑ j ∈ Finset.range n, (R j).upper) := by
  let F := fun p : ℝ × ℝ ↦ realAppendixKernel ⟨i.val,by omega⟩ a b w p.1 p.2
  let D (j k : ℕ) := ((cells j k).getD (integer 0)).upper
  have hF : Continuous (fun p ↦ variableSign negative (F p)) := by
    have h := continuous_realAppendixKernel ⟨i.val,by omega⟩ a b w hw
    cases negative
    · exact h
    · exact h.neg
  have hRows (j : ℕ) (hj : j < n) : (R j).upper = ∑ k ∈ Finset.range m, D j k := by
    have h := (boxRow_checked _ _ (hr j hj)).2
    simpa only [D, segment_list_range_sum] using h
  have hD := rectangle_integral_le_darboux (n := n) (m := m) zero_le_one hZ hn hm hF D
    (fun j hj k hk u hu z hz ↦
      (hc j hj k hk u hu z hz _ ((boxRow_checked _ _ (hr j hj)).1 k (List.mem_range.mpr hk))).2)
  have H : (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range m, D j k) =
      ∑ j ∈ Finset.range n, (R j).upper := by
    apply Finset.sum_congr rfl
    intro j hj
    exact (hRows j (Finset.mem_range.mp hj)).symm
  rw [H] at hD
  exact hD

#print axioms segmentDarboux_jet_upper
end MathProofs.SequentialRobustLearning
