import MathProofs.SequentialDyadicGapShortRowLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

private theorem row00 :
    lookup.row C (0,offsetDecode 0) (quadNodes 16) = get rowLiterals 0 0 := by
  decide +kernel

private theorem row01 :
    lookup.row C (0,offsetDecode 1) (quadNodes 16) = get rowLiterals 0 1 := by
  decide +kernel

private theorem row02 :
    lookup.row C (0,offsetDecode 2) (quadNodes 16) = get rowLiterals 0 2 := by
  decide +kernel

private theorem row03 :
    lookup.row C (0,offsetDecode 3) (quadNodes 16) = get rowLiterals 0 3 := by
  decide +kernel

private theorem row04 :
    lookup.row C (0,offsetDecode 4) (quadNodes 16) = get rowLiterals 0 4 := by
  decide +kernel

private theorem row05 :
    lookup.row C (0,offsetDecode 5) (quadNodes 16) = get rowLiterals 0 5 := by
  decide +kernel

private theorem row06 :
    lookup.row C (0,offsetDecode 6) (quadNodes 16) = get rowLiterals 0 6 := by
  decide +kernel

private theorem row07 :
    lookup.row C (0,offsetDecode 7) (quadNodes 16) = get rowLiterals 0 7 := by
  decide +kernel

private theorem row08 :
    lookup.row C (0,offsetDecode 8) (quadNodes 16) = get rowLiterals 0 8 := by
  decide +kernel

private theorem row09 :
    lookup.row C (0,offsetDecode 9) (quadNodes 16) = get rowLiterals 0 9 := by
  decide +kernel

private theorem row10 :
    lookup.row C (0,offsetDecode 10) (quadNodes 16) = get rowLiterals 0 10 := by
  decide +kernel

private theorem row11 :
    lookup.row C (0,offsetDecode 11) (quadNodes 16) = get rowLiterals 0 11 := by
  decide +kernel

private theorem row12 :
    lookup.row C (0,offsetDecode 12) (quadNodes 16) = get rowLiterals 0 12 := by
  decide +kernel

private theorem row13 :
    lookup.row C (0,offsetDecode 13) (quadNodes 16) = get rowLiterals 0 13 := by
  decide +kernel

private theorem row14 :
    lookup.row C (0,offsetDecode 14) (quadNodes 16) = get rowLiterals 0 14 := by
  decide +kernel

private theorem row15 :
    lookup.row C (0,offsetDecode 15) (quadNodes 16) = get rowLiterals 0 15 := by
  decide +kernel

private theorem row16 :
    lookup.row C (0,offsetDecode 16) (quadNodes 16) = get rowLiterals 0 16 := by
  decide +kernel

private theorem row17 :
    lookup.row C (0,offsetDecode 17) (quadNodes 16) = get rowLiterals 0 17 := by
  decide +kernel

private theorem row18 :
    lookup.row C (0,offsetDecode 18) (quadNodes 16) = get rowLiterals 0 18 := by
  decide +kernel

private theorem row19 :
    lookup.row C (0,offsetDecode 19) (quadNodes 16) = get rowLiterals 0 19 := by
  decide +kernel

theorem checkedRows00 (a : Fin 20) :
    lookup.row C (0,offsetDecode a) (quadNodes 16) = get rowLiterals 0 a := by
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

#print axioms checkedRows00
end MathProofs.SequentialRobustLearning.GapShortLiterals
