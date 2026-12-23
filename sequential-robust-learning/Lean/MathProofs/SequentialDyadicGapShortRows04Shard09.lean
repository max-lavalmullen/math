import MathProofs.SequentialDyadicGapShortRowLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem anchor04Row18 :
    lookup.row C (4,offsetDecode 18) (quadNodes 16) = get rowLiterals 4 18 := by
  decide +kernel

theorem anchor04Row19 :
    lookup.row C (4,offsetDecode 19) (quadNodes 16) = get rowLiterals 4 19 := by
  decide +kernel

end MathProofs.SequentialRobustLearning.GapShortLiterals
