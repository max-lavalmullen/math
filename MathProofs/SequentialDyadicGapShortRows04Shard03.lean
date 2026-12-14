import MathProofs.SequentialDyadicGapShortRowLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem anchor04Row06 :
    lookup.row C (4,offsetDecode 6) (quadNodes 16) = get rowLiterals 4 6 := by
  decide +kernel

theorem anchor04Row07 :
    lookup.row C (4,offsetDecode 7) (quadNodes 16) = get rowLiterals 4 7 := by
  decide +kernel

end MathProofs.SequentialRobustLearning.GapShortLiterals
