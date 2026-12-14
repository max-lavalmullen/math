import MathProofs.SequentialDyadicGapShortLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

private def rowK (j : Fin 16) : Bool :=
  finiteRowCheck (n := 20) (fun k ↦ gapShortTimeQ B W (j,offsetDecode k)) (fun k ↦ some (get literalK j k))

private theorem rowK00 : rowK 0 = true := by decide +kernel
private theorem rowK01 : rowK 1 = true := by decide +kernel
private theorem rowK02 : rowK 2 = true := by decide +kernel
private theorem rowK03 : rowK 3 = true := by decide +kernel
private theorem rowK04 : rowK 4 = true := by decide +kernel
private theorem rowK05 : rowK 5 = true := by decide +kernel
private theorem rowK06 : rowK 6 = true := by decide +kernel
private theorem rowK07 : rowK 7 = true := by decide +kernel
private theorem rowK08 : rowK 8 = true := by decide +kernel
private theorem rowK09 : rowK 9 = true := by decide +kernel
private theorem rowK10 : rowK 10 = true := by decide +kernel
private theorem rowK11 : rowK 11 = true := by decide +kernel
private theorem rowK12 : rowK 12 = true := by decide +kernel
private theorem rowK13 : rowK 13 = true := by decide +kernel
private theorem rowK14 : rowK 14 = true := by decide +kernel
private theorem rowK15 : rowK 15 = true := by decide +kernel

theorem checkedK : ∀ j : Fin 16, ∀ k : Fin 20, gapShortTimeQ B W (j,offsetDecode k) = some (get literalK j k) := by
  apply finiteRows_sound
  intro j
  change rowK j = true
  fin_cases j
  · exact rowK00
  · exact rowK01
  · exact rowK02
  · exact rowK03
  · exact rowK04
  · exact rowK05
  · exact rowK06
  · exact rowK07
  · exact rowK08
  · exact rowK09
  · exact rowK10
  · exact rowK11
  · exact rowK12
  · exact rowK13
  · exact rowK14
  · exact rowK15

#print axioms checkedK
end MathProofs.SequentialRobustLearning.GapShortLiterals
