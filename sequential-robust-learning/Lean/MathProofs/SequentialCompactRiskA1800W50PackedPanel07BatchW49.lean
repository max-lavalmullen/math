import MathProofs.SequentialCompactRiskA1800W50BatchW49P140to143
import MathProofs.SequentialCompactRiskA1800W50BatchW49P144to147
import MathProofs.SequentialCompactRiskA1800W50BatchW49P148to151
import MathProofs.SequentialCompactRiskA1800W50BatchW49P152to155
import MathProofs.SequentialCompactRiskA1800W50BatchW49P156to159

open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.Panel07
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem checked (k : Fin 10) (t : Bool) :
    let p : CompactRiskTimeW50 := (⟨7,by decide⟩,k,t)
    ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P140.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P141.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P142.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P143.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P144.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P145.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P146.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P147.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P148.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P149.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P150.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P151.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P152.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P153.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P154.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P155.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P156.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P157.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P158.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P159.checked
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.Panel07
