import MathProofs.SequentialDyadicVariableGrid
import MathProofs.SequentialDyadicFactoredJet

open scoped BigOperators
open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1700000

def variableFactoredCell (i : Fin 3) (negative : Bool) (eval : DyadicBox → Option DyadicBox)
    (A B W : DyadicBox) (Z : ℤ) (n m j k : ℕ) :=
  (factoredFastJet i eval A B W (uniformCellBox 1 n j) (uniformCellBox Z m k)).map
    (fun D ↦ if negative then D.neg else D)

def variableFactoredRow (i : Fin 3) (negative : Bool) (eval : DyadicBox → Option DyadicBox)
    (A B W : DyadicBox) (Z : ℤ) (n m j : ℕ) :=
  sumBoxes (variableFactoredCell i negative eval A B W Z n m j) (List.range m)

theorem variableFactoredCell_sound (i : Fin 3) (negative : Bool)
    {A B W D : DyadicBox} {a b w u z : ℝ} {Z : ℤ} {n m j k : ℕ}
    {eval : DyadicBox → Option DyadicBox} (hExp : ExpSound eval)
    (hn : 0 < n) (hm : 0 < m) (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hw' : w ∈ Ioo 0 1) (hZ : 0 ≤ Z)
    (hu : u ∈ Icc (panelPoint 0 1 n j) (panelPoint 0 1 n (j+1)))
    (hz : z ∈ Icc (panelPoint 0 (Z:ℝ) m k) (panelPoint 0 (Z:ℝ) m (k+1)))
    (he : variableFactoredCell i negative eval A B W Z n m j k = some D) :
    D.Holds (variableSign negative (realAppendixKernel ⟨i.val,by omega⟩ a b w u z)) := by
  have hU : (uniformCellBox 1 n j).Holds u := uniformCellBox_sound hn (by simpa using hu)
  have hV : (uniformCellBox Z m k).Holds z := uniformCellBox_sound hm hz
  have hu0 : 0 ≤ u := (show 0 ≤ panelPoint 0 1 n j by unfold panelPoint panelStep; positivity).trans hu.1
  have hZ₀ : (0:ℝ) ≤ (Z:ℝ) := by exact_mod_cast hZ
  have hk₀ : 0 ≤ panelPoint 0 (Z:ℝ) m k := by
    unfold panelPoint panelStep
    simp only [zero_add,sub_zero]
    exact mul_nonneg (div_nonneg hZ₀ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hz0 : 0 ≤ z := hk₀.trans hz.1
  cases H : factoredFastJet i eval A B W (uniformCellBox 1 n j) (uniformCellBox Z m k) with
  | none => simp [variableFactoredCell,H] at he
  | some X =>
    have hD : (if negative then X.neg else X) = D := by simpa [variableFactoredCell,H] using he
    have hX := factoredFastJet_sound i hExp ha hb hw hU hV ha0 hb0 hw' hu0 hz0 H
    rw [←hD]
    cases negative
    · exact hX
    · exact holds_neg hX

theorem variableFactoredGrid_upper (i : Fin 3) (negative : Bool)
    {A B W : DyadicBox} {a b w Amax : ℝ} {Z : ℤ} {n m : ℕ}
    {eval : DyadicBox → Option DyadicBox} (hExp : ExpSound eval) (R : ℕ → DyadicBox)
    (hn : 0 < n) (hm : 0 < m) (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hw' : w ∈ Ioo 0 1) (hA : Amax ∈ Icc 0 6) (hM : |a| ≤ Amax)
    (hZ : Amax+6 ≤ (Z:ℝ))
    (hr : ∀ j < n, variableFactoredRow i negative eval A B W Z n m j = some (R j)) :
    variableSign negative (integratedSaddleJet i a b w) ≤
      (panelStep 0 1 n * panelStep 0 (Z:ℝ) m)*(∑ j ∈ Finset.range n, (R j).upper)
      + (4:ℝ)/10^5 := by
  have hZ₀ : 0 ≤ Z := by exact_mod_cast (show (0:ℝ) ≤ (Z:ℝ) by linarith [hA.1])
  exact variableDarboux_jet_upper i negative (variableFactoredCell i negative eval A B W Z n m) R
    hn hm hA hM hw' hZ (fun _ _ _ _ _ hu _ hz _ he ↦
      variableFactoredCell_sound i negative hExp hn hm ha hb hw ha0 hb0 hw' hZ₀ hu hz he) hr

#print axioms variableFactoredGrid_upper
end MathProofs.SequentialRobustLearning
