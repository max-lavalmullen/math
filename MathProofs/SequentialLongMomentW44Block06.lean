import MathProofs.SequentialLongMomentW44Table

namespace MathProofs.SequentialRobustLearning
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000

theorem longMomentBlock06_w44 (i : Fin 10) :
    |rationalPanelMoment (60+i.val) - exactPanelMoment (60+i.val)| ≤
      momentBoundW44 (60+i.val) := by
  fin_cases i <;> decide +kernel
#print axioms longMomentBlock06_w44
end MathProofs.SequentialRobustLearning
