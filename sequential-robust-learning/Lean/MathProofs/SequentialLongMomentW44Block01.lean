import MathProofs.SequentialLongMomentW44Table

namespace MathProofs.SequentialRobustLearning
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000

theorem longMomentBlock01_w44 (i : Fin 10) :
    |rationalPanelMoment (10+i.val) - exactPanelMoment (10+i.val)| ≤
      momentBoundW44 (10+i.val) := by
  fin_cases i <;> decide +kernel
#print axioms longMomentBlock01_w44
end MathProofs.SequentialRobustLearning
