import MathProofs.SequentialDyadicGapShortRowLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem anchor05Row04 :
    lookup.row C (5,offsetDecode 4) (quadNodes 16) = get rowLiterals 5 4 := by
  decide +kernel

theorem anchor05Row05 :
    lookup.row C (5,offsetDecode 5) (quadNodes 16) = get rowLiterals 5 5 := by
  decide +kernel

end MathProofs.SequentialRobustLearning.GapShortLiterals
