import MathProofs.SequentialLongMomentW44Table

namespace MathProofs.SequentialRobustLearning
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000

theorem longMomentBlock05_w44 (i : Fin 10) :
    |rationalPanelMoment (50+i.val) - exactPanelMoment (50+i.val)| ≤
      momentBoundW44 (50+i.val) := by
  fin_cases i <;> decide +kernel
#print axioms longMomentBlock05_w44
end MathProofs.SequentialRobustLearning
