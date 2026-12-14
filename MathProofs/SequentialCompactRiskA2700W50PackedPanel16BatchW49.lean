import MathProofs.SequentialCompactRiskA2700W50BatchW49P320to323
import MathProofs.SequentialCompactRiskA2700W50BatchW49P324to327
import MathProofs.SequentialCompactRiskA2700W50BatchW49P328to331
import MathProofs.SequentialCompactRiskA2700W50BatchW49P332to335
import MathProofs.SequentialCompactRiskA2700W50BatchW49P336to339

open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.Panel16
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem checked (k : Fin 10) (t : Bool) :
    let p : CompactRiskTimeW50 := (⟨16,by decide⟩,k,t)
    ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P320.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P321.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P322.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P323.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P324.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P325.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P326.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P327.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P328.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P329.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P330.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P331.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P332.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P333.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P334.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P335.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P336.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P337.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P338.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P339.checked
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.Panel16
