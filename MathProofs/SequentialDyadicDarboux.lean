import MathProofs.SequentialDarbouxBoxes
import MathProofs.SequentialDyadicQuadrature

/-! Checked pointwise interval bounds also supply an integral bound on the
actual appendix kernel, without evaluating a high-order quadrature grid. -/
open scoped BigOperators
open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1000000

def uniformCellBox (t : ℤ) (n j : ℕ) : DyadicBox :=
  (ratio (t*(j:ℤ)) n).hull (ratio (t*((j:ℤ)+1)) n)

theorem uniformCellBox_sound {t : ℤ} {n j : ℕ} (hn : 0 < n) {s : ℝ}
    (hs : s ∈ Icc (panelPoint 0 (t:ℝ) n j) (panelPoint 0 (t:ℝ) n (j+1))) :
    (uniformCellBox t n j).Holds s := by
  have hn' : (0:ℤ) < (n:ℤ) := by exact_mod_cast hn
  apply holds_hull_between (holds_ratio _ _ hn') (holds_ratio _ _ hn')
  · convert hs.1 using 1
    unfold panelPoint panelStep
    push_cast
    ring
  · convert hs.2 using 1
    unfold panelPoint panelStep
    push_cast
    ring

def evalDarbouxCell (i : Fin 4) (A B W : DyadicBox) (n m j k : ℕ) : Option DyadicBox :=
  DExpr.Eval (DExpr.values A B W (uniformCellBox 1 n j) (uniformCellBox 14 m k)) (DExpr.appendixExpr i)

theorem evalDarbouxCell_sound (i : Fin 4) {A B W D : DyadicBox} {a b w u z : ℝ} {n m j k : ℕ}
    (hn : 0 < n) (hm : 0 < m) (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w)
    (hu : u ∈ Icc (panelPoint 0 1 n j) (panelPoint 0 1 n (j+1)))
    (hz : z ∈ Icc (panelPoint 0 14 m k) (panelPoint 0 14 m (k+1)))
    (he : evalDarbouxCell i A B W n m j k = some D) :
    D.Holds (realAppendixKernel i a b w u z) := by
  have h0 : 0 ≤ panelPoint 0 1 n j := by
    unfold panelPoint panelStep
    positivity
  have hU : (uniformCellBox 1 n j).Holds u :=
    uniformCellBox_sound hn (by simpa only [Int.cast_one] using hu)
  have hZ : (uniformCellBox 14 m k).Holds z :=
    uniformCellBox_sound hm (by simpa only [Int.cast_ofNat] using hz)
  exact DExpr.eval_appendixExpr_sound i (h0.trans hu.1) ha hb hw hU hZ he

noncomputable def darbouxSumUpper (n m : ℕ) (box : ℕ → ℕ → DyadicBox) : ℝ :=
  (panelStep 0 1 n * panelStep 0 14 m) *
    ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range m, (box j k).upper

theorem appendixDarboux_rectangle_upper (i : Fin 4)
    {A B W : DyadicBox} {a b w : ℝ} {n m : ℕ} (box : ℕ → ℕ → DyadicBox)
    (hn : 0 < n) (hm : 0 < m) (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw' : w ∈ Ioo 0 1)
    (he : ∀ j < n, ∀ k < m, evalDarbouxCell i A B W n m j k = some (box j k)) :
    (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..14, realAppendixKernel i a b w u z) ≤ darbouxSumUpper n m box := by
  apply rectangle_integral_le_darboux zero_le_one (by norm_num) hn hm (continuous_realAppendixKernel i a b w hw')
  intro j hj k hk u hu z hz
  exact (evalDarbouxCell_sound i hn hm ha hb hw hu hz (he j hj k hk)).2

theorem appendixDarboux_jet_upper (i : Fin 3) {a b w P : ℝ}
    (ha : |a| ≤ 11/2) (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1)
    (hp : (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..14,
      realAppendixKernel ⟨i.val,by omega⟩ a b w u z) ≤ P) :
    integratedSaddleJet i a b w ≤ P + 28*appendixKernelModulus ⟨i.val,by omega⟩/10^13 + 2/10^12 := by
  have h₁ := (abs_le.mp (appendix_jet_full_error i ha hb hw)).2
  have h₂ := (abs_le.mp (appendixRectRule_error ⟨i.val,by omega⟩ ha hb hw)).1
  linarith only [hp,h₁,h₂]

#print axioms evalDarbouxCell_sound
#print axioms appendixDarboux_rectangle_upper
#print axioms appendixDarboux_jet_upper
end MathProofs.SequentialRobustLearning
