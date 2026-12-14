import MathProofs.SequentialDyadicGapShortRowLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem anchor06Row16 :
    lookup.row C (6,offsetDecode 16) (quadNodes 16) = get rowLiterals 6 16 := by
  decide +kernel

theorem anchor06Row17 :
    lookup.row C (6,offsetDecode 17) (quadNodes 16) = get rowLiterals 6 17 := by
  decide +kernel

end MathProofs.SequentialRobustLearning.GapShortLiterals
