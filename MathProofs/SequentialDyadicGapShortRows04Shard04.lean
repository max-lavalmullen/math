import MathProofs.SequentialDyadicGapShortRowLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem anchor04Row08 :
    lookup.row C (4,offsetDecode 8) (quadNodes 16) = get rowLiterals 4 8 := by
  decide +kernel

theorem anchor04Row09 :
    lookup.row C (4,offsetDecode 9) (quadNodes 16) = get rowLiterals 4 9 := by
  decide +kernel

end MathProofs.SequentialRobustLearning.GapShortLiterals
