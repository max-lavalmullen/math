import MathProofs.SequentialCompactRiskA2700W50BatchW49P260to263
import MathProofs.SequentialCompactRiskA2700W50BatchW49P264to267
import MathProofs.SequentialCompactRiskA2700W50BatchW49P268to271
import MathProofs.SequentialCompactRiskA2700W50BatchW49P272to275
import MathProofs.SequentialCompactRiskA2700W50BatchW49P276to279

open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.Panel13
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem checked (k : Fin 10) (t : Bool) :
    let p : CompactRiskTimeW50 := (⟨13,by decide⟩,k,t)
    ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P260.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P261.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P262.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P263.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P264.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P265.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P266.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P267.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P268.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P269.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P270.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P271.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P272.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P273.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P274.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P275.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P276.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P277.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P278.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P279.checked
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.Panel13
