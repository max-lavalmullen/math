import MathProofs.SequentialCompactRiskA2700W50BatchW49P080to083
import MathProofs.SequentialCompactRiskA2700W50BatchW49P084to087
import MathProofs.SequentialCompactRiskA2700W50BatchW49P088to091
import MathProofs.SequentialCompactRiskA2700W50BatchW49P092to095
import MathProofs.SequentialCompactRiskA2700W50BatchW49P096to099

open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.Panel04
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem checked (k : Fin 10) (t : Bool) :
    let p : CompactRiskTimeW50 := (⟨4,by decide⟩,k,t)
    ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P080.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P081.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P082.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P083.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P084.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P085.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P086.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P087.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P088.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P089.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P090.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P091.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P092.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P093.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P094.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P095.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P096.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P097.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P098.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P099.checked
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.Panel04
