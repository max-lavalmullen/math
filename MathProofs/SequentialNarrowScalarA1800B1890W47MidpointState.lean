import MathProofs.SequentialNarrowScalarA1800B1890W47MidpointState00
import MathProofs.SequentialNarrowScalarA1800B1890W47MidpointState03
import MathProofs.SequentialNarrowScalarA1800B1890W47MidpointState06

namespace MathProofs.SequentialRobustLearning.NarrowScalarA1800B1890W47
open DyadicBox
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem statePanelAll : (∑ j ∈ Finset.range 9, statePanelSummand j) = (-10113593784341646576798382871808330579:ℤ) := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,panel00,panel01,panel02,panel03,panel04,panel05,panel06,panel07,panel08]
  decide +kernel
#print axioms statePanelAll
end MathProofs.SequentialRobustLearning.NarrowScalarA1800B1890W47
