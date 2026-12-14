import MathProofs.SequentialDyadicGapShortRowLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem anchor05Row14 :
    lookup.row C (5,offsetDecode 14) (quadNodes 16) = get rowLiterals 5 14 := by
  decide +kernel

theorem anchor05Row15 :
    lookup.row C (5,offsetDecode 15) (quadNodes 16) = get rowLiterals 5 15 := by
  decide +kernel

end MathProofs.SequentialRobustLearning.GapShortLiterals
