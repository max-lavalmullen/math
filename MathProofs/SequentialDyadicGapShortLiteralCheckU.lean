import MathProofs.SequentialDyadicGapShortLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

private def rowU (j : Fin 16) : Bool :=
  finiteRowCheck (n := 20) (fun k ↦ gapShortTimeWeight (j,offsetDecode k)) (fun k ↦ get literalU j k)

private theorem rowU00 : rowU 0 = true := by decide +kernel
private theorem rowU01 : rowU 1 = true := by decide +kernel
private theorem rowU02 : rowU 2 = true := by decide +kernel
private theorem rowU03 : rowU 3 = true := by decide +kernel
private theorem rowU04 : rowU 4 = true := by decide +kernel
private theorem rowU05 : rowU 5 = true := by decide +kernel
private theorem rowU06 : rowU 6 = true := by decide +kernel
private theorem rowU07 : rowU 7 = true := by decide +kernel
private theorem rowU08 : rowU 8 = true := by decide +kernel
private theorem rowU09 : rowU 9 = true := by decide +kernel
private theorem rowU10 : rowU 10 = true := by decide +kernel
private theorem rowU11 : rowU 11 = true := by decide +kernel
private theorem rowU12 : rowU 12 = true := by decide +kernel
private theorem rowU13 : rowU 13 = true := by decide +kernel
private theorem rowU14 : rowU 14 = true := by decide +kernel
private theorem rowU15 : rowU 15 = true := by decide +kernel

theorem checkedU : ∀ j : Fin 16, ∀ k : Fin 20, gapShortTimeWeight (j,offsetDecode k) = get literalU j k := by
  apply finiteRows_sound
  intro j
  change rowU j = true
  fin_cases j
  · exact rowU00
  · exact rowU01
  · exact rowU02
  · exact rowU03
  · exact rowU04
  · exact rowU05
  · exact rowU06
  · exact rowU07
  · exact rowU08
  · exact rowU09
  · exact rowU10
  · exact rowU11
  · exact rowU12
  · exact rowU13
  · exact rowU14
  · exact rowU15

#print axioms checkedU
end MathProofs.SequentialRobustLearning.GapShortLiterals
