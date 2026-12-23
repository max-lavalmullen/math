import MathProofs.SequentialDyadicGapWeightSharp
import MathProofs.SequentialDyadicGapWeightGrid

open scoped BigOperators
open Set
namespace MathProofs.SequentialRobustLearning
namespace DyadicBox
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000

def weightSharpCell (B W U Z : DyadicBox) : ℤ :=
  let X := B.mul U
  match expChecked ((X.mul Z).neg), expChecked (X.squareBox.divInt 2), stablePhi Z with
  | some R, some T, some P =>
    let E := ((integer 2).mul R).mul T
    if 0 < E.lo then gapWeightSharpMagLower U W R E P else 0
  | _, _, _ => 0

theorem weightSharpCell_sound {B W U Z : DyadicBox} {b w u z : ℝ}
    (hb : B.Holds b) (hw : W.Holds w) (hw₀ : w ∈ Ioo 0 1) (hu : U.Holds u)
    (hu₀ : 0 ≤ u) (hz : Z.Holds z) :
    (weightSharpCell B W U Z : ℝ)/(scale:ℝ) ≤ -gapWeightJet b w u z := by
  let X := B.mul U
  have h0 : 0 ≤ -gapWeightJet b w u z := neg_nonneg.mpr (gapWeightJet_nonpos hu₀ hw₀)
  unfold weightSharpCell
  dsimp only
  split
  next R T P hR hT hP =>
    split
    next hE =>
      have hR' := holds_expChecked (holds_neg (holds_mul (holds_mul hb hu) hz)) hR
      have hT' := holds_expChecked (holds_divInt (holds_squareBox (holds_mul hb hu)) (d := 2) (by decide)) hT
      have hT'' : T.Holds (Real.exp (b^2*u^2/2)) := by
        convert hT' using 2
        push_cast
        ring
      have h2 : (integer 2).Holds (2:ℝ) := by simpa using holds_integer 2
      exact gapWeightSharpMagLower_sound hu hw hw₀ hu₀ hR'
        (holds_mul (holds_mul h2 hR') hT'') (stablePhi_sound hz hP) hE
    next => simpa using h0
  next => simpa using h0

def weightSharpGridLower (B W : DyadicBox) (Z : ℤ) (n m j k : ℕ) : ℤ :=
  weightSharpCell B W (weightPanelBox 1 n j) (weightPanelBox Z m k)

theorem weightSharpGridLower_sound {B W : DyadicBox} {Z : ℤ} {n m j k : ℕ} {b w u z : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hb : B.Holds b) (hw : W.Holds w) (hw₀ : w ∈ Ioo 0 1)
    (hu : u ∈ Icc (panelPoint 0 1 n j) (panelPoint 0 1 n (j+1)))
    (hz : z ∈ Icc (panelPoint 0 (Z:ℝ) m k) (panelPoint 0 (Z:ℝ) m (k+1))) :
    (weightSharpGridLower B W Z n m j k : ℝ)/(scale:ℝ) ≤ -gapWeightJet b w u z := by
  have hU : (weightPanelBox 1 n j).Holds u := weightPanelBox_sound hn (by simpa using hu)
  have hZ := weightPanelBox_sound hm hz
  have hu₀ : 0 ≤ u := le_trans (by unfold panelPoint panelStep; positivity) hu.1
  exact weightSharpCell_sound hb hw hw₀ hU hu₀ hZ

def weightSharpGridRow (B W : DyadicBox) (Z : ℤ) (n m j : ℕ) : ℤ :=
  (List.ofFn (fun k : Fin m ↦ weightSharpGridLower B W Z n m j k)).sum

theorem weightSharpGridRow_eq (B W : DyadicBox) (Z : ℤ) (n m j : ℕ) :
    weightSharpGridRow B W Z n m j = ∑ k ∈ Finset.range m, weightSharpGridLower B W Z n m j k := by
  simp only [weightSharpGridRow,List.sum_ofFn,Fin.sum_univ_eq_sum_range]

theorem gapWeight_secant_of_sharp_rows {B W : DyadicBox} {Z : ℤ} {n m : ℕ} {b l r : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hZ : 0 ≤ Z) (hb : B.Holds b)
    (hW : ∀ w ∈ Ioo l r, W.Holds w) (hl : l ∈ Ioo (0:ℝ) 1)
    (hr : r ∈ Ioo (0:ℝ) 1) (hlr : l < r) (v : ℕ → ℤ)
    (hv : ∀ j < n, weightSharpGridRow B W Z n m j = v j) :
    (J b b r - J 0 b r) - (J b b l - J 0 b l) ≤
      -(r-l)*(panelStep 0 1 n * panelStep 0 (Z:ℝ) m) *
        ((∑ j ∈ Finset.range n, v j : ℤ) : ℝ)/(scale:ℝ) := by
  have hd := gapWeight_secant_of_darboux (b := b) hl hr hlr (by exact_mod_cast hZ) hn hm
    (fun j k ↦ (weightSharpGridLower B W Z n m j k : ℝ)/(scale:ℝ))
    (fun j _ k _ u hu z hz w hw ↦ weightSharpGridLower_sound hn hm hb (hW w hw)
      ⟨hl.1.trans hw.1,hw.2.trans hr.2⟩ hu hz)
  have hs : (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range m,
      (weightSharpGridLower B W Z n m j k : ℝ)/(scale:ℝ)) =
      ((∑ j ∈ Finset.range n, v j : ℤ) : ℝ)/(scale:ℝ) := by
    simp_rw [← Finset.sum_div, ← Int.cast_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro j hj
    rw [← weightSharpGridRow_eq,hv j (Finset.mem_range.mp hj)]
  rw [hs] at hd
  simpa only [mul_div_assoc] using hd

#print axioms weightSharpCell_sound
#print axioms weightSharpGridLower_sound
#print axioms gapWeight_secant_of_sharp_rows
end DyadicBox
end MathProofs.SequentialRobustLearning
