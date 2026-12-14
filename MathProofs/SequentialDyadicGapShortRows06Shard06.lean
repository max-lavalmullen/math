import MathProofs.SequentialDyadicGapShortRowLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem anchor06Row12 :
    lookup.row C (6,offsetDecode 12) (quadNodes 16) = get rowLiterals 6 12 := by
  decide +kernel

theorem anchor06Row13 :
    lookup.row C (6,offsetDecode 13) (quadNodes 16) = get rowLiterals 6 13 := by
  decide +kernel

end MathProofs.SequentialRobustLearning.GapShortLiterals
