import MathProofs.SequentialCompactRiskA2700W50BatchW49P120to123
import MathProofs.SequentialCompactRiskA2700W50BatchW49P124to127
import MathProofs.SequentialCompactRiskA2700W50BatchW49P128to131
import MathProofs.SequentialCompactRiskA2700W50BatchW49P132to135
import MathProofs.SequentialCompactRiskA2700W50BatchW49P136to139

open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.Panel06
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem checked (k : Fin 10) (t : Bool) :
    let p : CompactRiskTimeW50 := (⟨6,by decide⟩,k,t)
    ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P120.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P121.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P122.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P123.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P124.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P125.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P126.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P127.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P128.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P129.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P130.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P131.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P132.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P133.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P134.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P135.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P136.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P137.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P138.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P139.checked
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.Panel06
