import MathProofs.SequentialDyadicGapShortRowLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem anchor06Row14 :
    lookup.row C (6,offsetDecode 14) (quadNodes 16) = get rowLiterals 6 14 := by
  decide +kernel

theorem anchor06Row15 :
    lookup.row C (6,offsetDecode 15) (quadNodes 16) = get rowLiterals 6 15 := by
  decide +kernel

end MathProofs.SequentialRobustLearning.GapShortLiterals
