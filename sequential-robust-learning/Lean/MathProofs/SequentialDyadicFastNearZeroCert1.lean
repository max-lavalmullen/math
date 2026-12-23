import MathProofs.SequentialDyadicFastNearZeroCert1Group0
import MathProofs.SequentialDyadicFastNearZeroCert1Group1
import MathProofs.SequentialDyadicFastNearZeroCert1Group2
import MathProofs.SequentialDyadicFastNearZeroCert1Group3
import MathProofs.SequentialDyadicFastNearZeroCert1Group4

namespace MathProofs.SequentialRobustLearning.NearZero
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

open FastRows1

private theorem allRows (j : ℕ) (hj : j < 20) :
    fastRow 1 j = some (R j) := by
  have he (x : Fin 20) : fastRow 1 x = some (R x) := by
    fin_cases x
    · exact row00
    · exact row01
    · exact row02
    · exact row03
    · exact row04
    · exact row05
    · exact row06
    · exact row07
    · exact row08
    · exact row09
    · exact row10
    · exact row11
    · exact row12
    · exact row13
    · exact row14
    · exact row15
    · exact row16
    · exact row17
    · exact row18
    · exact row19
  exact he ⟨j,hj⟩

private theorem sum_checked : (∑ j ∈ Finset.range 20, (R j).hi) = (-1079802075361961109840200662906886820238:ℤ) := by
  decide +kernel

theorem firstDerivNeg_fastCell1 {a b w : ℝ}
    (ha : a ∈ Icc (0:ℝ) (1/5)) (hc : a ∈ Icc ((1:ℝ)/20) ((1+1)/20))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    deriv (fun A ↦ J A b w) a < 0 := by
  apply slope_neg_of_fastRows ha (c := 1) (by norm_num at hc ⊢; exact hc) hb hw R allRows
  rw [sumRowUppers_eq,sum_checked]
  norm_num [panelStep,scale]

#print axioms firstDerivNeg_fastCell1
end MathProofs.SequentialRobustLearning.NearZero
