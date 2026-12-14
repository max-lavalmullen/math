import MathProofs.SequentialDyadicGapShortRowLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem anchor04Row00 :
    lookup.row C (4,offsetDecode 0) (quadNodes 16) = get rowLiterals 4 0 := by
  decide +kernel

theorem anchor04Row01 :
    lookup.row C (4,offsetDecode 1) (quadNodes 16) = get rowLiterals 4 1 := by
  decide +kernel

end MathProofs.SequentialRobustLearning.GapShortLiterals
