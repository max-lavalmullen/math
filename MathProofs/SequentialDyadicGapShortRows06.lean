import MathProofs.SequentialDyadicGapShortRows06Shard00
import MathProofs.SequentialDyadicGapShortRows06Shard01
import MathProofs.SequentialDyadicGapShortRows06Shard02
import MathProofs.SequentialDyadicGapShortRows06Shard03
import MathProofs.SequentialDyadicGapShortRows06Shard04
import MathProofs.SequentialDyadicGapShortRows06Shard05
import MathProofs.SequentialDyadicGapShortRows06Shard06
import MathProofs.SequentialDyadicGapShortRows06Shard07
import MathProofs.SequentialDyadicGapShortRows06Shard08
import MathProofs.SequentialDyadicGapShortRows06Shard09

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem checkedRows06 (a : Fin 20) :
    lookup.row C (6,offsetDecode a) (quadNodes 16) = get rowLiterals 6 a := by
  fin_cases a
  · exact anchor06Row00
  · exact anchor06Row01
  · exact anchor06Row02
  · exact anchor06Row03
  · exact anchor06Row04
  · exact anchor06Row05
  · exact anchor06Row06
  · exact anchor06Row07
  · exact anchor06Row08
  · exact anchor06Row09
  · exact anchor06Row10
  · exact anchor06Row11
  · exact anchor06Row12
  · exact anchor06Row13
  · exact anchor06Row14
  · exact anchor06Row15
  · exact anchor06Row16
  · exact anchor06Row17
  · exact anchor06Row18
  · exact anchor06Row19

#print axioms checkedRows06
end MathProofs.SequentialRobustLearning.GapShortLiterals
