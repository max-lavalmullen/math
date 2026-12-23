import MathProofs.SequentialMiddleScalarA2263B2353W48MidpointState00
import MathProofs.SequentialMiddleScalarA2263B2353W48MidpointState03
import MathProofs.SequentialMiddleScalarA2263B2353W48MidpointState06
import MathProofs.SequentialMiddleScalarA2263B2353W48MidpointState09

namespace MathProofs.SequentialRobustLearning.MiddleScalarA2263B2353W48
open DyadicBox
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem statePanelAll : (∑ j ∈ Finset.range 11, statePanelSummand j) = (-9597180713762860441898432677466959681:ℤ) := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,panel00,panel01,panel02,panel03,panel04,panel05,panel06,panel07,panel08,panel09,panel10]
  decide +kernel
#print axioms statePanelAll
end MathProofs.SequentialRobustLearning.MiddleScalarA2263B2353W48
