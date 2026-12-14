import MathProofs.SequentialDyadicGapShortLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

private def rowZ (j : Fin 16) : Bool :=
  finiteRowCheck (n := 20) (fun k ↦ gapShortObsWeight (j,offsetDecode k)) (fun k ↦ some (get literalZ j k))

private theorem rowZ00 : rowZ 0 = true := by decide +kernel
private theorem rowZ01 : rowZ 1 = true := by decide +kernel
private theorem rowZ02 : rowZ 2 = true := by decide +kernel
private theorem rowZ03 : rowZ 3 = true := by decide +kernel
private theorem rowZ04 : rowZ 4 = true := by decide +kernel
private theorem rowZ05 : rowZ 5 = true := by decide +kernel
private theorem rowZ06 : rowZ 6 = true := by decide +kernel
private theorem rowZ07 : rowZ 7 = true := by decide +kernel
private theorem rowZ08 : rowZ 8 = true := by decide +kernel
private theorem rowZ09 : rowZ 9 = true := by decide +kernel
private theorem rowZ10 : rowZ 10 = true := by decide +kernel
private theorem rowZ11 : rowZ 11 = true := by decide +kernel
private theorem rowZ12 : rowZ 12 = true := by decide +kernel
private theorem rowZ13 : rowZ 13 = true := by decide +kernel
private theorem rowZ14 : rowZ 14 = true := by decide +kernel
private theorem rowZ15 : rowZ 15 = true := by decide +kernel

theorem checkedZ : ∀ j : Fin 16, ∀ k : Fin 20, gapShortObsWeight (j,offsetDecode k) = some (get literalZ j k) := by
  apply finiteRows_sound
  intro j
  change rowZ j = true
  fin_cases j
  · exact rowZ00
  · exact rowZ01
  · exact rowZ02
  · exact rowZ03
  · exact rowZ04
  · exact rowZ05
  · exact rowZ06
  · exact rowZ07
  · exact rowZ08
  · exact rowZ09
  · exact rowZ10
  · exact rowZ11
  · exact rowZ12
  · exact rowZ13
  · exact rowZ14
  · exact rowZ15

#print axioms checkedZ
end MathProofs.SequentialRobustLearning.GapShortLiterals
