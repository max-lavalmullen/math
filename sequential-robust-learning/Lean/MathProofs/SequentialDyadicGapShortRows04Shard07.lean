import MathProofs.SequentialDyadicGapShortRowLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem anchor04Row14 :
    lookup.row C (4,offsetDecode 14) (quadNodes 16) = get rowLiterals 4 14 := by
  decide +kernel

theorem anchor04Row15 :
    lookup.row C (4,offsetDecode 15) (quadNodes 16) = get rowLiterals 4 15 := by
  decide +kernel

end MathProofs.SequentialRobustLearning.GapShortLiterals
