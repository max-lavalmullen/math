import MathProofs.SequentialDyadicFactoredJet

/-! One signed rectangle checker for risk, both shoulder slopes, and
curvature. The sign is applied before taking each upper corner. -/
open scoped BigOperators
open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1300000

def signedJet (negative : Bool) (x : ℝ) : ℝ := if negative then -x else x

def factoredJetCell (i : Fin 3) (negative : Bool) (eval : DyadicBox → Option DyadicBox)
    (A B W : DyadicBox) (n m j k : ℕ) :=
  (factoredFastJet i eval A B W (uniformCellBox 1 n j) (uniformCellBox 14 m k)).map
    (fun D ↦ if negative then D.neg else D)

def factoredJetRow (i : Fin 3) (negative : Bool) (eval : DyadicBox → Option DyadicBox)
    (A B W : DyadicBox) (n m j : ℕ) :=
  sumBoxes (factoredJetCell i negative eval A B W n m j) (List.range m)

theorem factoredJetCell_sound (i : Fin 3) (negative : Bool)
    {A B W D : DyadicBox} {a b w u z : ℝ} {n m j k : ℕ}
    {eval : DyadicBox → Option DyadicBox} (hExp : ExpSound eval)
    (hn : 0 < n) (hm : 0 < m) (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hw' : w ∈ Ioo 0 1)
    (hu : u ∈ Icc (panelPoint 0 1 n j) (panelPoint 0 1 n (j+1)))
    (hz : z ∈ Icc (panelPoint 0 14 m k) (panelPoint 0 14 m (k+1)))
    (he : factoredJetCell i negative eval A B W n m j k = some D) :
    D.Holds (signedJet negative (realAppendixKernel ⟨i.val,by omega⟩ a b w u z)) := by
  have hU : (uniformCellBox 1 n j).Holds u := uniformCellBox_sound hn (by simpa using hu)
  have hZ : (uniformCellBox 14 m k).Holds z := uniformCellBox_sound hm (by simpa using hz)
  have hu0 : 0 ≤ u := (show 0 ≤ panelPoint 0 1 n j by unfold panelPoint panelStep; positivity).trans hu.1
  have hz0 : 0 ≤ z := (show 0 ≤ panelPoint 0 14 m k by unfold panelPoint panelStep; positivity).trans hz.1
  cases H : factoredFastJet i eval A B W (uniformCellBox 1 n j) (uniformCellBox 14 m k) with
  | none => simp [factoredJetCell,H] at he
  | some X =>
    have hD : (if negative then X.neg else X) = D := by simpa [factoredJetCell,H] using he
    have hX := factoredFastJet_sound i hExp ha hb hw hU hZ ha0 hb0 hw' hu0 hz0 H
    rw [←hD]
    cases negative
    · exact hX
    · exact holds_neg hX

private theorem signed_range_sum (m : ℕ) (G : ℕ → ℝ) :
    ((List.range m).map G).sum = ∑ k ∈ Finset.range m, G k := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem factoredShapeGrid_upper (i : Fin 3) (negative : Bool)
    {A B W : DyadicBox} {a b w : ℝ} {n m : ℕ}
    {eval : DyadicBox → Option DyadicBox} (hExp : ExpSound eval) (R : ℕ → DyadicBox)
    (hn : 0 < n) (hm : 0 < m) (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha' : |a| ≤ 11/2) (hb' : |b| ≤ 9/4) (hw' : w ∈ Ioo 0 1)
    (he : ∀ j < n, factoredJetRow i negative eval A B W n m j = some (R j)) :
    signedJet negative (integratedSaddleJet i a b w) ≤
      (panelStep 0 1 n * panelStep 0 14 m) * (∑ j ∈ Finset.range n, (R j).upper)
      + 28*appendixKernelModulus ⟨i.val,by omega⟩/10^13 + 2/10^12 := by
  let F := fun p : ℝ × ℝ ↦ realAppendixKernel ⟨i.val,by omega⟩ a b w p.1 p.2
  let D (j k : ℕ) := ((factoredJetCell i negative eval A B W n m j k).getD (integer 0)).upper
  have hRows (j : ℕ) (hj : j < n) : (R j).upper = ∑ k ∈ Finset.range m, D j k := by
    have hh := (boxRow_checked _ _ (he j hj)).2
    simpa only [D,signed_range_sum] using hh
  have hF : Continuous (fun p ↦ signedJet negative (F p)) := by
    have h := continuous_realAppendixKernel ⟨i.val,by omega⟩ a b w hw'
    cases negative
    · exact h
    · exact h.neg
  have hD := rectangle_integral_le_darboux (n := n) (m := m) zero_le_one
    (by norm_num : (0:ℝ) ≤ 14) hn hm hF D (fun j hj k hk u hu z hz ↦
      (factoredJetCell_sound i negative hExp hn hm ha hb hw ha0 hb0 hw' hu hz
        ((boxRow_checked _ _ (he j hj)).1 k (List.mem_range.mpr hk))).2)
  have H : (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range m, D j k) =
      ∑ j ∈ Finset.range n, (R j).upper := by
    apply Finset.sum_congr rfl
    intro j hj
    exact (hRows j (Finset.mem_range.mp hj)).symm
  rw [H] at hD
  cases negative
  · exact appendixDarboux_jet_upper i ha' hb' hw' hD
  · simp only [signedJet, if_true, intervalIntegral.integral_neg] at hD ⊢
    have h₁ := (abs_le.mp (appendix_jet_full_error i ha' hb' hw')).1
    have h₂ := (abs_le.mp (appendixRectRule_error ⟨i.val,by omega⟩ ha' hb' hw')).2
    linarith only [hD,h₁,h₂]

#print axioms factoredShapeGrid_upper
end MathProofs.SequentialRobustLearning
