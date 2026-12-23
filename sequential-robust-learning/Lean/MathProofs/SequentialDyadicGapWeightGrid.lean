import MathProofs.SequentialDyadicGapWeight
import MathProofs.SequentialGaussianGapWeightTransfer

open scoped BigOperators
open Set
namespace MathProofs.SequentialRobustLearning
namespace DyadicBox
set_option maxHeartbeats 1100000

def weightPanelBox (Z : ℤ) (n j : ℕ) : DyadicBox :=
  (ratio (Z*(j:ℤ)) (n:ℤ)).hull (ratio (Z*((j+1:ℕ):ℤ)) (n:ℤ))

theorem weightPanelBox_sound {Z : ℤ} {n j : ℕ} {x : ℝ} (hn : 0 < n)
    (hx : x ∈ Icc (panelPoint 0 (Z:ℝ) n j) (panelPoint 0 (Z:ℝ) n (j+1))) :
    (weightPanelBox Z n j).Holds x := by
  have hnI : 0 < (n:ℤ) := by exact_mod_cast hn
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hP (k : ℕ) : ((Z*(k:ℤ):ℤ):ℝ)/(n:ℤ) = panelPoint 0 (Z:ℝ) n k := by
    unfold panelPoint panelStep
    push_cast
    field_simp [hnR]
  unfold weightPanelBox
  apply holds_hull_between (holds_ratio _ _ hnI) (holds_ratio _ _ hnI)
  · rw [hP]; exact hx.1
  · rw [hP]; exact hx.2

def weightGridLower (B W : DyadicBox) (Z : ℤ) (n m j k : ℕ) : ℤ :=
  match gapWeightCell B W (weightPanelBox 1 n j) (weightPanelBox Z m k) with
  | none => 0
  | some D => D.lo

theorem weightGridLower_sound {B W : DyadicBox} {Z : ℤ} {n m j k : ℕ} {b w u z : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hb : B.Holds b) (hw : W.Holds w) (hw₀ : w ∈ Ioo 0 1)
    (hu : u ∈ Icc (panelPoint 0 1 n j) (panelPoint 0 1 n (j+1)))
    (hz : z ∈ Icc (panelPoint 0 (Z:ℝ) m k) (panelPoint 0 (Z:ℝ) m (k+1))) :
    (weightGridLower B W Z n m j k : ℝ)/(scale:ℝ) ≤ -gapWeightJet b w u z := by
  have hU : (weightPanelBox 1 n j).Holds u := weightPanelBox_sound hn (by simpa using hu)
  have hZ := weightPanelBox_sound hm hz
  have hu₀ : 0 ≤ u := le_trans (by unfold panelPoint panelStep; positivity) hu.1
  unfold weightGridLower
  cases hh : gapWeightCell B W (weightPanelBox 1 n j) (weightPanelBox Z m k) with
  | none => simpa using neg_nonneg.mpr (gapWeightJet_nonpos (b := b) (z := z) hu₀ hw₀)
  | some D => exact (gapWeightCell_sound hb hw hw₀ hU hu₀ hZ hh).1

def weightGridRow (B W : DyadicBox) (Z : ℤ) (n m j : ℕ) : ℤ :=
  (List.ofFn (fun k : Fin m ↦ weightGridLower B W Z n m j k)).sum

theorem weightGridRow_eq (B W : DyadicBox) (Z : ℤ) (n m j : ℕ) :
    weightGridRow B W Z n m j = ∑ k ∈ Finset.range m, weightGridLower B W Z n m j k := by
  simp only [weightGridRow,List.sum_ofFn,Fin.sum_univ_eq_sum_range]

theorem gapWeight_secant_of_rows {B W : DyadicBox} {Z : ℤ} {n m : ℕ} {b l r : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hZ : 0 ≤ Z) (hb : B.Holds b)
    (hW : ∀ w ∈ Ioo l r, W.Holds w) (hl : l ∈ Ioo (0:ℝ) 1)
    (hr : r ∈ Ioo (0:ℝ) 1) (hlr : l < r) (v : ℕ → ℤ)
    (hv : ∀ j < n, weightGridRow B W Z n m j = v j) :
    (J b b r - J 0 b r) - (J b b l - J 0 b l) ≤
      -(r-l)*(panelStep 0 1 n * panelStep 0 (Z:ℝ) m) *
        ((∑ j ∈ Finset.range n, v j : ℤ) : ℝ)/(scale:ℝ) := by
  have hd := gapWeight_secant_of_darboux (b := b) hl hr hlr (by exact_mod_cast hZ) hn hm
    (fun j k ↦ (weightGridLower B W Z n m j k : ℝ)/(scale:ℝ))
    (fun j _ k _ u hu z hz w hw ↦ weightGridLower_sound hn hm hb (hW w hw)
      ⟨hl.1.trans hw.1,hw.2.trans hr.2⟩ hu hz)
  have hs : (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range m,
      (weightGridLower B W Z n m j k : ℝ)/(scale:ℝ)) =
      ((∑ j ∈ Finset.range n, v j : ℤ) : ℝ)/(scale:ℝ) := by
    simp_rw [← Finset.sum_div, ← Int.cast_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro j hj
    rw [← weightGridRow_eq,hv j (Finset.mem_range.mp hj)]
  rw [hs] at hd
  simpa only [mul_div_assoc] using hd

#print axioms weightGridLower_sound
#print axioms gapWeight_secant_of_rows
end DyadicBox
end MathProofs.SequentialRobustLearning
