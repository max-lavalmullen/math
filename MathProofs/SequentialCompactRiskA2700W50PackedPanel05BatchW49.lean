import MathProofs.SequentialCompactRiskA2700W50BatchW49P100to103
import MathProofs.SequentialCompactRiskA2700W50BatchW49P104to107
import MathProofs.SequentialCompactRiskA2700W50BatchW49P108to111
import MathProofs.SequentialCompactRiskA2700W50BatchW49P112to115
import MathProofs.SequentialCompactRiskA2700W50BatchW49P116to119

open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.Panel05
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem checked (k : Fin 10) (t : Bool) :
    let p : CompactRiskTimeW50 := (⟨5,by decide⟩,k,t)
    ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P100.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P101.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P102.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P103.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P104.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P105.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P106.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P107.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P108.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P109.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P110.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P111.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P112.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P113.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P114.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P115.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P116.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P117.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P118.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P119.checked
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.Panel05
