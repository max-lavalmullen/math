import MathProofs.SequentialDyadicGapShortRowLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem anchor04Row16 :
    lookup.row C (4,offsetDecode 16) (quadNodes 16) = get rowLiterals 4 16 := by
  decide +kernel

theorem anchor04Row17 :
    lookup.row C (4,offsetDecode 17) (quadNodes 16) = get rowLiterals 4 17 := by
  decide +kernel

end MathProofs.SequentialRobustLearning.GapShortLiterals
