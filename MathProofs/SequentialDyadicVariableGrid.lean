import MathProofs.SequentialGaussianVariableRectTransfer
import MathProofs.SequentialDyadicDarboux
import MathProofs.SequentialDyadicNearZeroGrid

/-! A signed compact-rectangle certificate with a variable observation
cutoff. Any checked box evaluator can supply the cells. -/
open scoped BigOperators
open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1700000

def variableSign (negative : Bool) (x : ℝ) : ℝ := if negative then -x else x

private theorem variable_list_range_sum (m : ℕ) (G : ℕ → ℝ) :
    ((List.range m).map G).sum = ∑ k ∈ Finset.range m, G k := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem variableDarboux_jet_upper (i : Fin 3) (negative : Bool)
    {a b w A Z : ℝ} {n m : ℕ} (cells : ℕ → ℕ → Option DyadicBox) (R : ℕ → DyadicBox)
    (hn : 0 < n) (hm : 0 < m) (hA : A ∈ Icc 0 6) (ha : |a| ≤ A) (hw : w ∈ Ioo 0 1)
    (hZ : A+6 ≤ Z)
    (hc : ∀ j < n, ∀ k < m, ∀ u ∈ Icc (panelPoint 0 1 n j) (panelPoint 0 1 n (j+1)),
      ∀ z ∈ Icc (panelPoint 0 Z m k) (panelPoint 0 Z m (k+1)), ∀ D,
        cells j k = some D → D.Holds
          (variableSign negative (realAppendixKernel ⟨i.val,by omega⟩ a b w u z)))
    (hr : ∀ j < n, sumBoxes (cells j) (List.range m) = some (R j)) :
    variableSign negative (integratedSaddleJet i a b w) ≤
      (panelStep 0 1 n * panelStep 0 Z m)*(∑ j ∈ Finset.range n, (R j).upper)
      + (4:ℝ)/10^5 := by
  let F := fun p : ℝ × ℝ ↦ realAppendixKernel ⟨i.val,by omega⟩ a b w p.1 p.2
  let D (j k : ℕ) := ((cells j k).getD (integer 0)).upper
  have hZ0 : 0 ≤ Z := by linarith [hA.1]
  have hF : Continuous (fun p ↦ variableSign negative (F p)) := by
    have h := continuous_realAppendixKernel ⟨i.val,by omega⟩ a b w hw
    cases negative
    · exact h
    · exact h.neg
  have hRows (j : ℕ) (hj : j < n) : (R j).upper = ∑ k ∈ Finset.range m, D j k := by
    have h := (boxRow_checked _ _ (hr j hj)).2
    simpa only [D, variable_list_range_sum] using h
  have hD := rectangle_integral_le_darboux (n := n) (m := m) zero_le_one hZ0 hn hm hF D
    (fun j hj k hk u hu z hz ↦
      (hc j hj k hk u hu z hz _ ((boxRow_checked _ _ (hr j hj)).1 k (List.mem_range.mpr hk))).2)
  have H : (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range m, D j k) =
      ∑ j ∈ Finset.range n, (R j).upper := by
    apply Finset.sum_congr rfl
    intro j hj
    exact (hRows j (Finset.mem_range.mp hj)).symm
  rw [H] at hD
  dsimp only [F] at hD
  have hE := abs_le.mp (variable_jet_rectangle_error i (b := b) hA ha hw hZ)
  cases negative
  · simp [variableSign] at hD ⊢
    linarith only [hE.2,hD]
  · simp [variableSign, intervalIntegral.integral_neg] at hD ⊢
    linarith only [hE.1,hD]

#print axioms variableDarboux_jet_upper
end MathProofs.SequentialRobustLearning
