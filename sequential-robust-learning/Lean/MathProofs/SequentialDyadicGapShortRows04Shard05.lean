import MathProofs.SequentialDyadicGapShortRowLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem anchor04Row10 :
    lookup.row C (4,offsetDecode 10) (quadNodes 16) = get rowLiterals 4 10 := by
  decide +kernel

theorem anchor04Row11 :
    lookup.row C (4,offsetDecode 11) (quadNodes 16) = get rowLiterals 4 11 := by
  decide +kernel

end MathProofs.SequentialRobustLearning.GapShortLiterals
