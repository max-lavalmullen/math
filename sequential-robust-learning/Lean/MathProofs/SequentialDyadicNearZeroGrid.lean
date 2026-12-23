import MathProofs.SequentialDyadicNearZero

/-! Transport kernel-checked row sums to the continuous first jet. -/
open scoped BigOperators
open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1100000

def stableFirstCell (A B W : DyadicBox) (n m j k : ℕ) :=
  stableFirstJet A B W (uniformCellBox 1 n j) (uniformCellBox 14 m k)

theorem stableFirstCell_sound {A B W D : DyadicBox} {a b w u z : ℝ} {n m j k : ℕ}
    (hn : 0 < n) (hm : 0 < m) (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hw' : w ∈ Ioo 0 1)
    (hu : u ∈ Icc (panelPoint 0 1 n j) (panelPoint 0 1 n (j+1)))
    (hz : z ∈ Icc (panelPoint 0 14 m k) (panelPoint 0 14 m (k+1)))
    (he : stableFirstCell A B W n m j k = some D) :
    D.Holds (realAppendixKernel 1 a b w u z) := by
  have hU : (uniformCellBox 1 n j).Holds u :=
    uniformCellBox_sound hn (by simpa only [Int.cast_one] using hu)
  have hZ : (uniformCellBox 14 m k).Holds z :=
    uniformCellBox_sound hm (by simpa only [Int.cast_ofNat] using hz)
  have hu0 : 0 ≤ u := (show 0 ≤ panelPoint 0 1 n j by unfold panelPoint panelStep; positivity).trans hu.1
  have hz0 : 0 ≤ z := (show 0 ≤ panelPoint 0 14 m k by unfold panelPoint panelStep; positivity).trans hz.1
  exact stableFirstJet_sound ha hb hw hU hZ ha0 hb0 hw' hu0 hz0 he

private theorem arith_upper_add (a b : DyadicBox) : (a.add b).upper = a.upper+b.upper := by
  unfold add upper
  push_cast
  ring

theorem boxRow_checked {T : Type} (f : T → Option DyadicBox) (s : List T) {R : DyadicBox}
    (h : sumBoxes f s = some R) :
    (∀ t ∈ s, f t = some ((f t).getD (integer 0))) ∧
      R.upper = (s.map fun t ↦ ((f t).getD (integer 0)).upper).sum := by
  induction s generalizing R with
  | nil =>
    have hR : integer 0 = R := Option.some.inj h
    rw [←hR]
    simp [integer,point,upper]
  | cons a s ih =>
    cases ha : f a with
    | none => simp [sumBoxes,ha] at h
    | some xa =>
      cases hs : sumBoxes f s with
      | none => simp [sumBoxes,ha,hs] at h
      | some xs =>
        have hR : xa.add xs = R := by simpa [sumBoxes,ha,hs] using h
        have H := ih hs
        constructor
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · simp [ha]
          · exact H.1 t ht
        · rw [←hR,arith_upper_add,H.2,List.map_cons,List.sum_cons,ha,Option.getD_some]

private theorem listRange_sum (m : ℕ) (G : ℕ → ℝ) :
    ((List.range m).map G).sum = ∑ k ∈ Finset.range m, G k := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ,Finset.sum_range_succ,ih]

def stableFirstRow (A B W : DyadicBox) (n m j : ℕ) : Option DyadicBox :=
  sumBoxes (stableFirstCell A B W n m j) (List.range m)

theorem stableDarboux_jet_upper {A B W : DyadicBox} {a b w : ℝ} {n m : ℕ}
    (R : ℕ → DyadicBox)
    (hn : 0 < n) (hm : 0 < m) (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha' : |a| ≤ 11/2) (hb' : |b| ≤ 9/4) (hw' : w ∈ Ioo 0 1)
    (he : ∀ j < n, stableFirstRow A B W n m j = some (R j)) :
    integratedSaddleJet 1 a b w ≤
      (panelStep 0 1 n * panelStep 0 14 m) * (∑ j ∈ Finset.range n, (R j).upper)
        + (72820:ℝ)/10^13 := by
  let D (j k : ℕ) := ((stableFirstCell A B W n m j k).getD (integer 0)).upper
  have hrows (j : ℕ) (hj : j < n) :
      (R j).upper = ∑ k ∈ Finset.range m, D j k := by
    have h := (boxRow_checked _ _ (he j hj)).2
    simpa only [D,listRange_sum] using h
  have hD := rectangle_integral_le_darboux (n := n) (m := m) zero_le_one
    (by norm_num : (0:ℝ) ≤ 14) hn hm (continuous_realAppendixKernel 1 a b w hw') D
    (fun j hj k hk u hu z hz ↦
      (stableFirstCell_sound hn hm ha hb hw ha0 hb0 hw' hu hz
        ((boxRow_checked _ _ (he j hj)).1 k (List.mem_range.mpr hk))).2)
  have H : (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range m, D j k) =
      ∑ j ∈ Finset.range n, (R j).upper := by
    apply Finset.sum_congr rfl
    intro j hj
    exact (hrows j (Finset.mem_range.mp hj)).symm
  rw [H] at hD
  have hp := appendixDarboux_jet_upper 1 ha' hb' hw' hD
  norm_num [appendixKernelModulus] at hp ⊢
  linarith only [hp]

#print axioms boxRow_checked
#print axioms stableDarboux_jet_upper
end MathProofs.SequentialRobustLearning
