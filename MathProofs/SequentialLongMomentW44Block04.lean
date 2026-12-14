import MathProofs.SequentialLongMomentW44Table

namespace MathProofs.SequentialRobustLearning
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000

theorem longMomentBlock04_w44 (i : Fin 10) :
    |rationalPanelMoment (40+i.val) - exactPanelMoment (40+i.val)| ≤
      momentBoundW44 (40+i.val) := by
  fin_cases i <;> decide +kernel
#print axioms longMomentBlock04_w44
end MathProofs.SequentialRobustLearning
