import MathProofs.SequentialDyadicGapShortRowLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem anchor05Row06 :
    lookup.row C (5,offsetDecode 6) (quadNodes 16) = get rowLiterals 5 6 := by
  decide +kernel

theorem anchor05Row07 :
    lookup.row C (5,offsetDecode 7) (quadNodes 16) = get rowLiterals 5 7 := by
  decide +kernel

end MathProofs.SequentialRobustLearning.GapShortLiterals
