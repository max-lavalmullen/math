import MathProofs.SequentialCompactRiskA1800W50BatchW49P200to203
import MathProofs.SequentialCompactRiskA1800W50BatchW49P204to207
import MathProofs.SequentialCompactRiskA1800W50BatchW49P208to211
import MathProofs.SequentialCompactRiskA1800W50BatchW49P212to215
import MathProofs.SequentialCompactRiskA1800W50BatchW49P216to219

open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.Panel10
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem checked (k : Fin 10) (t : Bool) :
    let p : CompactRiskTimeW50 := (⟨10,by decide⟩,k,t)
    ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P200.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P201.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P202.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P203.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P204.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P205.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P206.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P207.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P208.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P209.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P210.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P211.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P212.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P213.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P214.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P215.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P216.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P217.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P218.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P219.checked
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.Panel10
