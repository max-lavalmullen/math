import MathProofs.SequentialDyadicGapShortRowLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem anchor05Row18 :
    lookup.row C (5,offsetDecode 18) (quadNodes 16) = get rowLiterals 5 18 := by
  decide +kernel

theorem anchor05Row19 :
    lookup.row C (5,offsetDecode 19) (quadNodes 16) = get rowLiterals 5 19 := by
  decide +kernel

end MathProofs.SequentialRobustLearning.GapShortLiterals
