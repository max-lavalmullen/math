import MathProofs.SequentialDyadicGapShortRowLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem anchor05Row00 :
    lookup.row C (5,offsetDecode 0) (quadNodes 16) = get rowLiterals 5 0 := by
  decide +kernel

theorem anchor05Row01 :
    lookup.row C (5,offsetDecode 1) (quadNodes 16) = get rowLiterals 5 1 := by
  decide +kernel

end MathProofs.SequentialRobustLearning.GapShortLiterals
