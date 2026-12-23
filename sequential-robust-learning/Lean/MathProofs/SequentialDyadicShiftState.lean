import MathProofs.SequentialDyadicSignedForecast
import MathProofs.SequentialGaussianShiftState

/-! Signed observation cells for the exact shifted state-error comparison. -/
open scoped BigOperators
open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1050000

theorem shiftedStateCellCore_sound {A B W U Z D : DyadicBox} {a b w u z : ℝ}
    {eval : DyadicBox → Option DyadicBox} (hExp : ExpSound eval)
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hu : U.Holds u) (hz : Z.Holds z)
    (hb' : 0 ≤ b) (hw' : w ∈ Ioo 0 1) (hu' : 0 ≤ u)
    (he : shiftedStateCellCore eval A B W U Z = some D) :
    D.Holds (shiftStateKernel a b w u z) := by
  unfold shiftedStateCellCore at he
  cases hp : signedForecast eval B W U (Z.add (A.mul U)) with
  | none => simp [hp] at he
  | some P =>
    cases hq : signedForecast eval B W U (Z.neg.add (A.mul U)) with
    | none => simp [hp,hq] at he
    | some Q =>
      cases hf : fastPhi eval Z with
      | none => simp [hp,hq,hf] at he
      | some F =>
        simp only [hp,hq,hf,Option.bind_some] at he
        rw [←Option.some.inj he]
        have hP := signedForecast_sound hExp hb hw hu (holds_add hz (holds_mul ha hu))
          hb' hw' hu' hp
        have hQ := signedForecast_sound hExp hb hw hu (holds_add (holds_neg hz) (holds_mul ha hu))
          hb' hw' hu' hq
        have hF := fastPhi_sound hExp hz hf
        have hH : (ratio 1 2).Holds (1/2:ℝ) := by simpa using holds_ratio 1 2 (by decide)
        exact holds_mul (holds_mul (holds_mul (holds_integer 2) hu) hF)
          (holds_add (holds_squareBox (holds_sub hH hP)) (holds_squareBox (holds_sub hH hQ)))

theorem shiftStateCell_sound {A B W D : DyadicBox} {a b w u z : ℝ} {n m j k : ℕ}
    {eval : DyadicBox → Option DyadicBox} (hExp : ExpSound eval)
    (hn : 0 < n) (hm : 0 < m) (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w)
    (hb0 : 0 ≤ b) (hw' : w ∈ Ioo 0 1)
    (hu : u ∈ Icc (panelPoint 0 1 n j) (panelPoint 0 1 n (j+1)))
    (hz : z ∈ Icc (panelPoint 0 6 m k) (panelPoint 0 6 m (k+1)))
    (he : shiftStateCell eval A B W n m j k = some D) :
    D.Holds (shiftStateKernel a b w u z) := by
  have hU : (uniformCellBox 1 n j).Holds u := uniformCellBox_sound hn (by simpa using hu)
  have hZ : (uniformCellBox 6 m k).Holds z := uniformCellBox_sound hm (by simpa using hz)
  have hu0 : 0 ≤ u := (show 0 ≤ panelPoint 0 1 n j by unfold panelPoint panelStep; positivity).trans hu.1
  exact shiftedStateCellCore_sound hExp ha hb hw hU hZ hb0 hw' hu0 he

private theorem shiftListRange_sum (m : ℕ) (G : ℕ → ℝ) :
    ((List.range m).map G).sum = ∑ k ∈ Finset.range m, G k := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem shiftDarboux_state_upper {A B W : DyadicBox} {a b w : ℝ} {n m : ℕ}
    {eval : DyadicBox → Option DyadicBox} (hExp : ExpSound eval) (R : ℕ → DyadicBox)
    (hn : 0 < n) (hm : 0 < m) (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w)
    (hb0 : 0 ≤ b) (hw' : w ∈ Ioo 0 1)
    (he : ∀ j < n, shiftStateRow eval A B W n m j = some (R j)) :
    saddleStateError a b w ≤
      (panelStep 0 1 n * panelStep 0 6 m) * (∑ j ∈ Finset.range n, (R j).upper) + 2/10^8 := by
  let D (j k : ℕ) := ((shiftStateCell eval A B W n m j k).getD (integer 0)).upper
  have hRows (j : ℕ) (hj : j < n) : (R j).upper = ∑ k ∈ Finset.range m, D j k := by
    have hh := (boxRow_checked _ _ (he j hj)).2
    simpa only [D,shiftListRange_sum] using hh
  have hD := rectangle_integral_le_darboux (n := n) (m := m) zero_le_one
    (by norm_num : (0:ℝ) ≤ 6) hn hm (continuous_shiftStateKernel a b w hw') D
    (fun j hj k hk u hu z hz ↦
      (shiftStateCell_sound hExp hn hm ha hb hw hb0 hw' hu hz
        ((boxRow_checked _ _ (he j hj)).1 k (List.mem_range.mpr hk))).2)
  have HH : (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range m, D j k) =
      ∑ j ∈ Finset.range n, (R j).upper := by
    apply Finset.sum_congr rfl
    intro j hj
    exact (hRows j (Finset.mem_range.mp hj)).symm
  rw [HH] at hD
  exact shiftState_rectangle_upper hw' hD

#print axioms shiftDarboux_state_upper
end MathProofs.SequentialRobustLearning
