import MathProofs.SequentialDyadicShortRowLiterals

namespace MathProofs.SequentialRobustLearning.ShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

private theorem row00 :
    lookup.row (14,offsetDecode 0) (quadNodes 14) = get rowLiterals 14 0 := by
  decide +kernel

private theorem row01 :
    lookup.row (14,offsetDecode 1) (quadNodes 14) = get rowLiterals 14 1 := by
  decide +kernel

private theorem row02 :
    lookup.row (14,offsetDecode 2) (quadNodes 14) = get rowLiterals 14 2 := by
  decide +kernel

private theorem row03 :
    lookup.row (14,offsetDecode 3) (quadNodes 14) = get rowLiterals 14 3 := by
  decide +kernel

private theorem row04 :
    lookup.row (14,offsetDecode 4) (quadNodes 14) = get rowLiterals 14 4 := by
  decide +kernel

private theorem row05 :
    lookup.row (14,offsetDecode 5) (quadNodes 14) = get rowLiterals 14 5 := by
  decide +kernel

private theorem row06 :
    lookup.row (14,offsetDecode 6) (quadNodes 14) = get rowLiterals 14 6 := by
  decide +kernel

private theorem row07 :
    lookup.row (14,offsetDecode 7) (quadNodes 14) = get rowLiterals 14 7 := by
  decide +kernel

private theorem row08 :
    lookup.row (14,offsetDecode 8) (quadNodes 14) = get rowLiterals 14 8 := by
  decide +kernel

private theorem row09 :
    lookup.row (14,offsetDecode 9) (quadNodes 14) = get rowLiterals 14 9 := by
  decide +kernel

private theorem row10 :
    lookup.row (14,offsetDecode 10) (quadNodes 14) = get rowLiterals 14 10 := by
  decide +kernel

private theorem row11 :
    lookup.row (14,offsetDecode 11) (quadNodes 14) = get rowLiterals 14 11 := by
  decide +kernel

private theorem row12 :
    lookup.row (14,offsetDecode 12) (quadNodes 14) = get rowLiterals 14 12 := by
  decide +kernel

private theorem row13 :
    lookup.row (14,offsetDecode 13) (quadNodes 14) = get rowLiterals 14 13 := by
  decide +kernel

private theorem row14 :
    lookup.row (14,offsetDecode 14) (quadNodes 14) = get rowLiterals 14 14 := by
  decide +kernel

private theorem row15 :
    lookup.row (14,offsetDecode 15) (quadNodes 14) = get rowLiterals 14 15 := by
  decide +kernel

private theorem row16 :
    lookup.row (14,offsetDecode 16) (quadNodes 14) = get rowLiterals 14 16 := by
  decide +kernel

private theorem row17 :
    lookup.row (14,offsetDecode 17) (quadNodes 14) = get rowLiterals 14 17 := by
  decide +kernel

private theorem row18 :
    lookup.row (14,offsetDecode 18) (quadNodes 14) = get rowLiterals 14 18 := by
  decide +kernel

private theorem row19 :
    lookup.row (14,offsetDecode 19) (quadNodes 14) = get rowLiterals 14 19 := by
  decide +kernel

theorem checkedRows14 (a : Fin 20) :
    lookup.row (14,offsetDecode a) (quadNodes 14) = get rowLiterals 14 a := by
  fin_cases a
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

#print axioms checkedRows14
end MathProofs.SequentialRobustLearning.ShortLiterals
