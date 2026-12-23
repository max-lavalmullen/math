import MathProofs.SequentialDyadicGapShortLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

private def rowT (j : Fin 16) : Bool :=
  finiteRowCheck (n := 20) (fun k ↦ gridTimeToOffsetSpan 16 S B.neg j (offsetDecode k)) (fun k ↦ some (get literalT j k))

private theorem rowT00 : rowT 0 = true := by decide +kernel
private theorem rowT01 : rowT 1 = true := by decide +kernel
private theorem rowT02 : rowT 2 = true := by decide +kernel
private theorem rowT03 : rowT 3 = true := by decide +kernel
private theorem rowT04 : rowT 4 = true := by decide +kernel
private theorem rowT05 : rowT 5 = true := by decide +kernel
private theorem rowT06 : rowT 6 = true := by decide +kernel
private theorem rowT07 : rowT 7 = true := by decide +kernel
private theorem rowT08 : rowT 8 = true := by decide +kernel
private theorem rowT09 : rowT 9 = true := by decide +kernel
private theorem rowT10 : rowT 10 = true := by decide +kernel
private theorem rowT11 : rowT 11 = true := by decide +kernel
private theorem rowT12 : rowT 12 = true := by decide +kernel
private theorem rowT13 : rowT 13 = true := by decide +kernel
private theorem rowT14 : rowT 14 = true := by decide +kernel
private theorem rowT15 : rowT 15 = true := by decide +kernel

theorem checkedT : ∀ j : Fin 16, ∀ k : Fin 20, gridTimeToOffsetSpan 16 S B.neg j (offsetDecode k) = some (get literalT j k) := by
  apply finiteRows_sound
  intro j
  change rowT j = true
  fin_cases j
  · exact rowT00
  · exact rowT01
  · exact rowT02
  · exact rowT03
  · exact rowT04
  · exact rowT05
  · exact rowT06
  · exact rowT07
  · exact rowT08
  · exact rowT09
  · exact rowT10
  · exact rowT11
  · exact rowT12
  · exact rowT13
  · exact rowT14
  · exact rowT15

#print axioms checkedT
end MathProofs.SequentialRobustLearning.GapShortLiterals
