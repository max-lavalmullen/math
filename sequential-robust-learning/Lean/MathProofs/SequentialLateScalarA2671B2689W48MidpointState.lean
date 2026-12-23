import MathProofs.SequentialLateScalarA2671B2689W48MidpointState00
import MathProofs.SequentialLateScalarA2671B2689W48MidpointState03
import MathProofs.SequentialLateScalarA2671B2689W48MidpointState06
import MathProofs.SequentialLateScalarA2671B2689W48MidpointState09

namespace MathProofs.SequentialRobustLearning.LateScalarA2671B2689W48
open DyadicBox
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem statePanelAll : (∑ j ∈ Finset.range 12, statePanelSummand j) = (-8393466080399105078266162671050726380:ℤ) := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,panel00,panel01,panel02,panel03,panel04,panel05,panel06,panel07,panel08,panel09,panel10,panel11]
  decide +kernel
#print axioms statePanelAll
end MathProofs.SequentialRobustLearning.LateScalarA2671B2689W48
