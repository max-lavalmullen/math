import MathProofs.SequentialDyadicGapShortRowLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem anchor06Row02 :
    lookup.row C (6,offsetDecode 2) (quadNodes 16) = get rowLiterals 6 2 := by
  decide +kernel

theorem anchor06Row03 :
    lookup.row C (6,offsetDecode 3) (quadNodes 16) = get rowLiterals 6 3 := by
  decide +kernel

end MathProofs.SequentialRobustLearning.GapShortLiterals
