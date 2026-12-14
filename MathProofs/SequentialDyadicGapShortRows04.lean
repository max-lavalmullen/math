import MathProofs.SequentialDyadicGapShortRows04Shard00
import MathProofs.SequentialDyadicGapShortRows04Shard01
import MathProofs.SequentialDyadicGapShortRows04Shard02
import MathProofs.SequentialDyadicGapShortRows04Shard03
import MathProofs.SequentialDyadicGapShortRows04Shard04
import MathProofs.SequentialDyadicGapShortRows04Shard05
import MathProofs.SequentialDyadicGapShortRows04Shard06
import MathProofs.SequentialDyadicGapShortRows04Shard07
import MathProofs.SequentialDyadicGapShortRows04Shard08
import MathProofs.SequentialDyadicGapShortRows04Shard09

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem checkedRows04 (a : Fin 20) :
    lookup.row C (4,offsetDecode a) (quadNodes 16) = get rowLiterals 4 a := by
  fin_cases a
  · exact anchor04Row00
  · exact anchor04Row01
  · exact anchor04Row02
  · exact anchor04Row03
  · exact anchor04Row04
  · exact anchor04Row05
  · exact anchor04Row06
  · exact anchor04Row07
  · exact anchor04Row08
  · exact anchor04Row09
  · exact anchor04Row10
  · exact anchor04Row11
  · exact anchor04Row12
  · exact anchor04Row13
  · exact anchor04Row14
  · exact anchor04Row15
  · exact anchor04Row16
  · exact anchor04Row17
  · exact anchor04Row18
  · exact anchor04Row19

#print axioms checkedRows04
end MathProofs.SequentialRobustLearning.GapShortLiterals
