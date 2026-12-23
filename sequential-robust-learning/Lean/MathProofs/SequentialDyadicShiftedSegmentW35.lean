import MathProofs.SequentialDyadicSegmentDarbouxW35
import MathProofs.SequentialDyadicSharedChunksW35

open scoped BigOperators
open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

def shiftedObsBox (L Z : ℤ) (m k : ℕ) : DyadicBox :=
  (integer L).add (uniformCellBox (Z-L) m k)

theorem shiftedObsBox_sound {L Z : ℤ} {m k : ℕ} {z : ℝ} (hm : 0 < m)
    (hz : z ∈ Icc (panelPoint (L:ℝ) (Z:ℝ) m k) (panelPoint (L:ℝ) (Z:ℝ) m (k+1))) :
    (shiftedObsBox L Z m k).Holds z := by
  have E (j : ℕ) : panelPoint (L:ℝ) (Z:ℝ) m j =
      (L:ℝ)+panelPoint 0 ((Z-L:ℤ):ℝ) m j := by simp [panelPoint,panelStep]
  have h : z-(L:ℝ) ∈ Icc (panelPoint 0 ((Z-L:ℤ):ℝ) m k)
      (panelPoint 0 ((Z-L:ℤ):ℝ) m (k+1)) := by
    constructor <;> linarith only [hz.1,hz.2,E k,E (k+1)]
  simpa [shiftedObsBox] using holds_add (holds_integer L) (uniformCellBox_sound hm h)

def segmentSharedCell (i : Fin 3) (negative : Bool) (eval : DyadicBox → Option DyadicBox)
    (A B W : DyadicBox) (L Z : ℤ) (n m j k : ℕ) :=
  (sharedFastJet i eval A B W (uniformCellBox 1 n j) (shiftedObsBox L Z m k)).map
    (fun D ↦ if negative then D.neg else D)

def segmentSharedRow (i : Fin 3) (negative : Bool) (eval : DyadicBox → Option DyadicBox)
    (A B W : DyadicBox) (L Z : ℤ) (n m j : ℕ) :=
  sumBoxes (segmentSharedCell i negative eval A B W L Z n m j) (List.range m)

theorem segmentSharedCell_sound (i : Fin 3) (negative : Bool)
    {A B W D : DyadicBox} {a b w u z : ℝ} {L Z : ℤ} {n m j k : ℕ}
    {eval : DyadicBox → Option DyadicBox} (hExp : ExpSound eval)
    (hn : 0 < n) (hm : 0 < m) (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hw' : w ∈ Ioo 0 1) (hL : 0 ≤ L) (hZ : L ≤ Z)
    (hu : u ∈ Icc (panelPoint 0 1 n j) (panelPoint 0 1 n (j+1)))
    (hz : z ∈ Icc (panelPoint (L:ℝ) (Z:ℝ) m k) (panelPoint (L:ℝ) (Z:ℝ) m (k+1)))
    (he : segmentSharedCell i negative eval A B W L Z n m j k = some D) :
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
  cases H : sharedFastJet i eval A B W (uniformCellBox 1 n j) (shiftedObsBox L Z m k) with
  | none => simp [segmentSharedCell,H] at he
  | some X =>
    have hD : (if negative then X.neg else X) = D := by simpa [segmentSharedCell,H] using he
    have hX := sharedFastJet_sound i hExp ha hb hw hU hV ha0 hb0 hw' hu0 hz0 H
    rw [←hD]
    cases negative
    · exact hX
    · exact holds_neg hX

theorem segmentSharedGrid_upper (i : Fin 3) (negative : Bool)
    {A B W : DyadicBox} {a b w : ℝ} {L Z : ℤ} {n m : ℕ}
    {eval : DyadicBox → Option DyadicBox} (hExp : ExpSound eval) (R : ℕ → DyadicBox)
    (hn : 0 < n) (hm : 0 < m) (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hw' : w ∈ Ioo 0 1) (hL : 0 ≤ L) (hZ : L ≤ Z)
    (hr : ∀ j < n, segmentSharedRow i negative eval A B W L Z n m j = some (R j)) :
    (∫ u in (0:ℝ)..1, ∫ z in (L:ℝ)..(Z:ℝ),
      variableSign negative (realAppendixKernel ⟨i.val,by omega⟩ a b w u z)) ≤
      (panelStep 0 1 n * panelStep (L:ℝ) (Z:ℝ) m)*(∑ j ∈ Finset.range n, (R j).upper) := by
  exact segmentDarboux_jet_upper i negative (segmentSharedCell i negative eval A B W L Z n m) R
    hn hm hw' (by exact_mod_cast hZ) (fun _ _ _ _ _ hu _ hz _ he ↦
      segmentSharedCell_sound i negative hExp hn hm ha hb hw ha0 hb0 hw' hL hZ hu hz he) hr

theorem split_jet_of_segment_bounds (i : Fin 3) (negative : Bool)
    {a b w A C Z v₁ v₂ : ℝ} (hA : A ∈ Icc 0 6) (ha : |a| ≤ A) (hw : w ∈ Ioo 0 1)
    (hc : 0 ≤ C) (hcz : C ≤ Z) (hZ : A+6 ≤ Z)
    (h₁ : (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..C,
      variableSign negative (realAppendixKernel ⟨i.val,by omega⟩ a b w u z)) ≤ v₁)
    (h₂ : (∫ u in (0:ℝ)..1, ∫ z in C..Z,
      variableSign negative (realAppendixKernel ⟨i.val,by omega⟩ a b w u z)) ≤ v₂) :
    variableSign negative (integratedSaddleJet i a b w) ≤ v₁+v₂+(4:ℝ)/10^5 := by
  let F := fun u z ↦ variableSign negative (realAppendixKernel ⟨i.val,by omega⟩ a b w u z)
  have hF : Continuous (Function.uncurry F) := by
    have h := continuous_realAppendixKernel ⟨i.val,by omega⟩ a b w hw
    cases negative
    · exact h
    · exact h.neg
  have hU (u : ℝ) : Continuous (F u) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have H (u : ℝ) : (∫ z in (0:ℝ)..C, F u z) + (∫ z in C..Z, F u z) =
      ∫ z in (0:ℝ)..Z, F u z :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hU u).intervalIntegrable 0 C) ((hU u).intervalIntegrable C Z)
  have hIC := intervalIntegrable_iterated_of_continuous (a:=0) (b:=1) (c:=0) (d:=C) zero_le_one hc hF
  have hIZ := intervalIntegrable_iterated_of_continuous (a:=0) (b:=1) (c:=C) (d:=Z) zero_le_one hcz hF
  change IntervalIntegrable (fun u ↦ ∫ z in (0:ℝ)..C, F u z) volume 0 1 at hIC
  change IntervalIntegrable (fun u ↦ ∫ z in C..Z, F u z) volume 0 1 at hIZ
  have hS : (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..Z, F u z) =
      (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..C, F u z) +
      (∫ u in (0:ℝ)..1, ∫ z in C..Z, F u z) := by
    rw [←intervalIntegral.integral_add hIC hIZ]
    simp_rw [H]
  have hE := abs_le.mp (variable_jet_rectangle_error i (b:=b) hA ha hw hZ)
  change (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..C, F u z) ≤ v₁ at h₁
  change (∫ u in (0:ℝ)..1, ∫ z in C..Z, F u z) ≤ v₂ at h₂
  cases negative
  · simp [F,variableSign] at hS h₁ h₂ ⊢
    linarith only [hE.2,hS,h₁,h₂]
  · simp [F,variableSign,intervalIntegral.integral_neg] at hS h₁ h₂ ⊢
    linarith only [hE.1,hS,h₁,h₂]

#print axioms segmentSharedGrid_upper
#print axioms split_jet_of_segment_bounds
end MathProofs.SequentialRobustLearning
