import MathProofs.SequentialCompactRiskA2700W50BatchW49P280to283
import MathProofs.SequentialCompactRiskA2700W50BatchW49P284to287
import MathProofs.SequentialCompactRiskA2700W50BatchW49P288to291
import MathProofs.SequentialCompactRiskA2700W50BatchW49P292to295
import MathProofs.SequentialCompactRiskA2700W50BatchW49P296to299

open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.Panel14
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem checked (k : Fin 10) (t : Bool) :
    let p : CompactRiskTimeW50 := (⟨14,by decide⟩,k,t)
    ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P280.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P281.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P282.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P283.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P284.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P285.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P286.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P287.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P288.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P289.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P290.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P291.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P292.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P293.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P294.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P295.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P296.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P297.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P298.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P299.checked
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.Panel14
