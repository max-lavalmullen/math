import MathProofs.SequentialLongMomentW44Table

namespace MathProofs.SequentialRobustLearning
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000

theorem longMomentBlock10_w44 (i : Fin 10) :
    |rationalPanelMoment (100+i.val) - exactPanelMoment (100+i.val)| ≤
      momentBoundW44 (100+i.val) := by
  fin_cases i <;> decide +kernel
#print axioms longMomentBlock10_w44
end MathProofs.SequentialRobustLearning
