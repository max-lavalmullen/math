import MathProofs.SequentialCompactRiskA2700W50BatchW49P020to023
import MathProofs.SequentialCompactRiskA2700W50BatchW49P024to027
import MathProofs.SequentialCompactRiskA2700W50BatchW49P028to031
import MathProofs.SequentialCompactRiskA2700W50BatchW49P032to035
import MathProofs.SequentialCompactRiskA2700W50BatchW49P036to039

open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.Panel01
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem checked (k : Fin 10) (t : Bool) :
    let p : CompactRiskTimeW50 := (⟨1,by decide⟩,k,t)
    ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P020.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P021.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P022.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P023.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P024.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P025.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P026.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P027.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P028.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P029.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P030.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P031.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P032.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P033.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P034.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P035.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P036.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P037.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P038.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P039.checked
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.Panel01
