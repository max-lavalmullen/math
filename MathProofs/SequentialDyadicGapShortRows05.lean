import MathProofs.SequentialDyadicGapShortRows05Shard00
import MathProofs.SequentialDyadicGapShortRows05Shard01
import MathProofs.SequentialDyadicGapShortRows05Shard02
import MathProofs.SequentialDyadicGapShortRows05Shard03
import MathProofs.SequentialDyadicGapShortRows05Shard04
import MathProofs.SequentialDyadicGapShortRows05Shard05
import MathProofs.SequentialDyadicGapShortRows05Shard06
import MathProofs.SequentialDyadicGapShortRows05Shard07
import MathProofs.SequentialDyadicGapShortRows05Shard08
import MathProofs.SequentialDyadicGapShortRows05Shard09

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem checkedRows05 (a : Fin 20) :
    lookup.row C (5,offsetDecode a) (quadNodes 16) = get rowLiterals 5 a := by
  fin_cases a
  · exact anchor05Row00
  · exact anchor05Row01
  · exact anchor05Row02
  · exact anchor05Row03
  · exact anchor05Row04
  · exact anchor05Row05
  · exact anchor05Row06
  · exact anchor05Row07
  · exact anchor05Row08
  · exact anchor05Row09
  · exact anchor05Row10
  · exact anchor05Row11
  · exact anchor05Row12
  · exact anchor05Row13
  · exact anchor05Row14
  · exact anchor05Row15
  · exact anchor05Row16
  · exact anchor05Row17
  · exact anchor05Row18
  · exact anchor05Row19

#print axioms checkedRows05
end MathProofs.SequentialRobustLearning.GapShortLiterals
