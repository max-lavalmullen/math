import MathProofs.SequentialDyadicGapShortLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

private def rowO (j : Fin 16) : Bool :=
  finiteRowCheck (n := 20) (fun k ↦ gridObsToOffsetSpan 16 S B.neg j (offsetDecode k)) (fun k ↦ some (get literalO j k))

private theorem rowO00 : rowO 0 = true := by decide +kernel
private theorem rowO01 : rowO 1 = true := by decide +kernel
private theorem rowO02 : rowO 2 = true := by decide +kernel
private theorem rowO03 : rowO 3 = true := by decide +kernel
private theorem rowO04 : rowO 4 = true := by decide +kernel
private theorem rowO05 : rowO 5 = true := by decide +kernel
private theorem rowO06 : rowO 6 = true := by decide +kernel
private theorem rowO07 : rowO 7 = true := by decide +kernel
private theorem rowO08 : rowO 8 = true := by decide +kernel
private theorem rowO09 : rowO 9 = true := by decide +kernel
private theorem rowO10 : rowO 10 = true := by decide +kernel
private theorem rowO11 : rowO 11 = true := by decide +kernel
private theorem rowO12 : rowO 12 = true := by decide +kernel
private theorem rowO13 : rowO 13 = true := by decide +kernel
private theorem rowO14 : rowO 14 = true := by decide +kernel
private theorem rowO15 : rowO 15 = true := by decide +kernel

theorem checkedO : ∀ j : Fin 16, ∀ k : Fin 20, gridObsToOffsetSpan 16 S B.neg j (offsetDecode k) = some (get literalO j k) := by
  apply finiteRows_sound
  intro j
  change rowO j = true
  fin_cases j
  · exact rowO00
  · exact rowO01
  · exact rowO02
  · exact rowO03
  · exact rowO04
  · exact rowO05
  · exact rowO06
  · exact rowO07
  · exact rowO08
  · exact rowO09
  · exact rowO10
  · exact rowO11
  · exact rowO12
  · exact rowO13
  · exact rowO14
  · exact rowO15

#print axioms checkedO
end MathProofs.SequentialRobustLearning.GapShortLiterals
