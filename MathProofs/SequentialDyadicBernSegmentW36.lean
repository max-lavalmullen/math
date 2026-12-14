import MathProofs.SequentialDyadicShiftedSegmentW35
import MathProofs.SequentialDyadicBernFastJetW36

open scoped BigOperators
open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

def bernSegmentCell (i : Fin 3) (negative : Bool) (eval : DyadicBox → Option DyadicBox)
    (A B W : DyadicBox) (L Z : ℤ) (n m j k : ℕ) :=
  (bernFastJet i eval A B W (uniformCellBox 1 n j) (shiftedObsBox L Z m k)).map
    (fun D ↦ if negative then D.neg else D)

def bernSegmentRow (i : Fin 3) (negative : Bool) (eval : DyadicBox → Option DyadicBox)
    (A B W : DyadicBox) (L Z : ℤ) (n m j : ℕ) :=
  sumBoxes (bernSegmentCell i negative eval A B W L Z n m j) (List.range m)

theorem bernSegmentCell_sound (i : Fin 3) (negative : Bool)
    {A B W D : DyadicBox} {a b w u z : ℝ} {L Z : ℤ} {n m j k : ℕ}
    {eval : DyadicBox → Option DyadicBox} (hExp : ExpSound eval)
    (hn : 0 < n) (hm : 0 < m) (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hw' : w ∈ Ioo 0 1) (hL : 0 ≤ L) (hZ : L ≤ Z)
    (hu : u ∈ Icc (panelPoint 0 1 n j) (panelPoint 0 1 n (j+1)))
    (hz : z ∈ Icc (panelPoint (L:ℝ) (Z:ℝ) m k) (panelPoint (L:ℝ) (Z:ℝ) m (k+1)))
    (he : bernSegmentCell i negative eval A B W L Z n m j k = some D) :
    D.Holds (variableSign negative (realAppendixKernel ⟨i.val,by omega⟩ a b w u z)) := by
  have hU : (uniformCellBox 1 n j).Holds u := uniformCellBox_sound hn (by simpa using hu)
  have hV := shiftedObsBox_sound hm hz
  have hu0 : 0 ≤ u := (show 0 ≤ panelPoint 0 1 n j by unfold panelPoint panelStep; positivity).trans hu.1
  have hL' : (0:ℝ) ≤ (L:ℝ) := by exact_mod_cast hL
  have hD' : (L:ℝ) ≤ (Z:ℝ) := by exact_mod_cast hZ
  have hk₀ : (0:ℝ) ≤ panelPoint (L:ℝ) (Z:ℝ) m k := by
    unfold panelPoint panelStep
    exact add_nonneg hL' (mul_nonneg (div_nonneg (sub_nonneg.mpr hD') (Nat.cast_nonneg m)) (Nat.cast_nonneg k))
  have hz0 : 0 ≤ z := hk₀.trans hz.1
  cases H : bernFastJet i eval A B W (uniformCellBox 1 n j) (shiftedObsBox L Z m k) with
  | none => simp [bernSegmentCell,H] at he
  | some X =>
    have hD : (if negative then X.neg else X) = D := by simpa [bernSegmentCell,H] using he
    have hX := bernFastJet_sound i hExp ha hb hw hU hV ha0 hb0 hw' hu0 hz0 H
    rw [←hD]
    cases negative
    · exact hX
    · exact holds_neg hX

theorem bernSegmentGrid_upper (i : Fin 3) (negative : Bool)
    {A B W : DyadicBox} {a b w : ℝ} {L Z : ℤ} {n m : ℕ}
    {eval : DyadicBox → Option DyadicBox} (hExp : ExpSound eval) (R : ℕ → DyadicBox)
    (hn : 0 < n) (hm : 0 < m) (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hw' : w ∈ Ioo 0 1) (hL : 0 ≤ L) (hZ : L ≤ Z)
    (hr : ∀ j < n, bernSegmentRow i negative eval A B W L Z n m j = some (R j)) :
    (∫ u in (0:ℝ)..1, ∫ z in (L:ℝ)..(Z:ℝ),
      variableSign negative (realAppendixKernel ⟨i.val,by omega⟩ a b w u z)) ≤
      (panelStep 0 1 n * panelStep (L:ℝ) (Z:ℝ) m)*(∑ j ∈ Finset.range n, (R j).upper) := by
  exact segmentDarboux_jet_upper i negative (bernSegmentCell i negative eval A B W L Z n m) R
    hn hm hw' (by exact_mod_cast hZ) (fun _ _ _ _ _ hu _ hz _ he ↦
      bernSegmentCell_sound i negative hExp hn hm ha hb hw ha0 hb0 hw' hL hZ hu hz he) hr

#print axioms bernSegmentGrid_upper
end MathProofs.SequentialRobustLearning
