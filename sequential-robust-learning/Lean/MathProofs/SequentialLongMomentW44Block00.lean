import MathProofs.SequentialLongMomentW44Table

namespace MathProofs.SequentialRobustLearning
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000

theorem longMomentBlock00_w44 (i : Fin 10) :
    |rationalPanelMoment (0+i.val) - exactPanelMoment (0+i.val)| ≤
      momentBoundW44 (0+i.val) := by
  fin_cases i <;> decide +kernel
#print axioms longMomentBlock00_w44
end MathProofs.SequentialRobustLearning
