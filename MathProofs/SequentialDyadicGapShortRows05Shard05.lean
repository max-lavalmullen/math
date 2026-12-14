import MathProofs.SequentialDyadicGapShortRowLiterals

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem anchor05Row10 :
    lookup.row C (5,offsetDecode 10) (quadNodes 16) = get rowLiterals 5 10 := by
  decide +kernel

theorem anchor05Row11 :
    lookup.row C (5,offsetDecode 11) (quadNodes 16) = get rowLiterals 5 11 := by
  decide +kernel

end MathProofs.SequentialRobustLearning.GapShortLiterals
