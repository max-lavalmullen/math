import MathProofs.SequentialDyadicGapShortRowLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem anchor04Row02 :
    lookup.row C (4,offsetDecode 2) (quadNodes 16) = get rowLiterals 4 2 := by
  decide +kernel

theorem anchor04Row03 :
    lookup.row C (4,offsetDecode 3) (quadNodes 16) = get rowLiterals 4 3 := by
  decide +kernel

end MathProofs.SequentialRobustLearning.GapShortLiterals
