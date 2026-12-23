import MathProofs.SequentialLongMomentW44Table

namespace MathProofs.SequentialRobustLearning
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000

theorem longMomentBlock08_w44 (i : Fin 10) :
    |rationalPanelMoment (80+i.val) - exactPanelMoment (80+i.val)| ≤
      momentBoundW44 (80+i.val) := by
  fin_cases i <;> decide +kernel
#print axioms longMomentBlock08_w44
end MathProofs.SequentialRobustLearning
