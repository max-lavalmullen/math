import MathProofs.SequentialDyadicGapShortLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

private def rowE (j : Fin 20) : Bool :=
  finiteRowCheck (n := 20) (fun k ↦ gridOffsetPairSpan 16 16 S B.neg (offsetDecode j) (offsetDecode k)) (fun k ↦ some (get literalE j k))

private theorem rowE00 : rowE 0 = true := by decide +kernel
private theorem rowE01 : rowE 1 = true := by decide +kernel
private theorem rowE02 : rowE 2 = true := by decide +kernel
private theorem rowE03 : rowE 3 = true := by decide +kernel
private theorem rowE04 : rowE 4 = true := by decide +kernel
private theorem rowE05 : rowE 5 = true := by decide +kernel
private theorem rowE06 : rowE 6 = true := by decide +kernel
private theorem rowE07 : rowE 7 = true := by decide +kernel
private theorem rowE08 : rowE 8 = true := by decide +kernel
private theorem rowE09 : rowE 9 = true := by decide +kernel
private theorem rowE10 : rowE 10 = true := by decide +kernel
private theorem rowE11 : rowE 11 = true := by decide +kernel
private theorem rowE12 : rowE 12 = true := by decide +kernel
private theorem rowE13 : rowE 13 = true := by decide +kernel
private theorem rowE14 : rowE 14 = true := by decide +kernel
private theorem rowE15 : rowE 15 = true := by decide +kernel
private theorem rowE16 : rowE 16 = true := by decide +kernel
private theorem rowE17 : rowE 17 = true := by decide +kernel
private theorem rowE18 : rowE 18 = true := by decide +kernel
private theorem rowE19 : rowE 19 = true := by decide +kernel

theorem checkedE : ∀ j : Fin 20, ∀ k : Fin 20, gridOffsetPairSpan 16 16 S B.neg (offsetDecode j) (offsetDecode k) = some (get literalE j k) := by
  apply finiteRows_sound
  intro j
  change rowE j = true
  fin_cases j
  · exact rowE00
  · exact rowE01
  · exact rowE02
  · exact rowE03
  · exact rowE04
  · exact rowE05
  · exact rowE06
  · exact rowE07
  · exact rowE08
  · exact rowE09
  · exact rowE10
  · exact rowE11
  · exact rowE12
  · exact rowE13
  · exact rowE14
  · exact rowE15
  · exact rowE16
  · exact rowE17
  · exact rowE18
  · exact rowE19

#print axioms checkedE
end MathProofs.SequentialRobustLearning.GapShortLiterals
