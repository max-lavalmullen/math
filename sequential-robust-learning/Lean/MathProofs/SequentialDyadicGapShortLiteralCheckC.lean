import MathProofs.SequentialDyadicGapShortLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

private def rowC (j : Fin 16) : Bool :=
  finiteRowCheck (n := 16) (fun k ↦ gridCoarseSpan S B.neg j k) (fun k ↦ some (get literalC j k))

private theorem rowC00 : rowC 0 = true := by decide +kernel
private theorem rowC01 : rowC 1 = true := by decide +kernel
private theorem rowC02 : rowC 2 = true := by decide +kernel
private theorem rowC03 : rowC 3 = true := by decide +kernel
private theorem rowC04 : rowC 4 = true := by decide +kernel
private theorem rowC05 : rowC 5 = true := by decide +kernel
private theorem rowC06 : rowC 6 = true := by decide +kernel
private theorem rowC07 : rowC 7 = true := by decide +kernel
private theorem rowC08 : rowC 8 = true := by decide +kernel
private theorem rowC09 : rowC 9 = true := by decide +kernel
private theorem rowC10 : rowC 10 = true := by decide +kernel
private theorem rowC11 : rowC 11 = true := by decide +kernel
private theorem rowC12 : rowC 12 = true := by decide +kernel
private theorem rowC13 : rowC 13 = true := by decide +kernel
private theorem rowC14 : rowC 14 = true := by decide +kernel
private theorem rowC15 : rowC 15 = true := by decide +kernel

theorem checkedC : ∀ j : Fin 16, ∀ k : Fin 16, gridCoarseSpan S B.neg j k = some (get literalC j k) := by
  apply finiteRows_sound
  intro j
  change rowC j = true
  fin_cases j
  · exact rowC00
  · exact rowC01
  · exact rowC02
  · exact rowC03
  · exact rowC04
  · exact rowC05
  · exact rowC06
  · exact rowC07
  · exact rowC08
  · exact rowC09
  · exact rowC10
  · exact rowC11
  · exact rowC12
  · exact rowC13
  · exact rowC14
  · exact rowC15

#print axioms checkedC
end MathProofs.SequentialRobustLearning.GapShortLiterals
