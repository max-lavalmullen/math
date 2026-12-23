import MathProofs.SequentialMiddleScalarA1890B1974W48MidpointState00
import MathProofs.SequentialMiddleScalarA1890B1974W48MidpointState03
import MathProofs.SequentialMiddleScalarA1890B1974W48MidpointState06
import MathProofs.SequentialMiddleScalarA1890B1974W48MidpointState09

namespace MathProofs.SequentialRobustLearning.MiddleScalarA1890B1974W48
open DyadicBox
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem statePanelAll : (∑ j ∈ Finset.range 11, statePanelSummand j) = (-10039878512665149128661641562797908970:ℤ) := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,panel00,panel01,panel02,panel03,panel04,panel05,panel06,panel07,panel08,panel09,panel10]
  decide +kernel
#print axioms statePanelAll
end MathProofs.SequentialRobustLearning.MiddleScalarA1890B1974W48
