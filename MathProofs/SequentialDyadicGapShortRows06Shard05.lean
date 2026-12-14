import MathProofs.SequentialDyadicGapShortRowLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem anchor06Row10 :
    lookup.row C (6,offsetDecode 10) (quadNodes 16) = get rowLiterals 6 10 := by
  decide +kernel

theorem anchor06Row11 :
    lookup.row C (6,offsetDecode 11) (quadNodes 16) = get rowLiterals 6 11 := by
  decide +kernel

end MathProofs.SequentialRobustLearning.GapShortLiterals
