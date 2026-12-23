import MathProofs.SequentialDyadicGapShortRowLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem anchor05Row12 :
    lookup.row C (5,offsetDecode 12) (quadNodes 16) = get rowLiterals 5 12 := by
  decide +kernel

theorem anchor05Row13 :
    lookup.row C (5,offsetDecode 13) (quadNodes 16) = get rowLiterals 5 13 := by
  decide +kernel

end MathProofs.SequentialRobustLearning.GapShortLiterals
