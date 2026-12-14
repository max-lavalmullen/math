import MathProofs.SequentialDyadicGapShortRowLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem anchor06Row06 :
    lookup.row C (6,offsetDecode 6) (quadNodes 16) = get rowLiterals 6 6 := by
  decide +kernel

theorem anchor06Row07 :
    lookup.row C (6,offsetDecode 7) (quadNodes 16) = get rowLiterals 6 7 := by
  decide +kernel

end MathProofs.SequentialRobustLearning.GapShortLiterals
