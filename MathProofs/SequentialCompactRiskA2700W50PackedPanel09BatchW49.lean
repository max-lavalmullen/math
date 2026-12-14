import MathProofs.SequentialCompactRiskA2700W50BatchW49P180to183
import MathProofs.SequentialCompactRiskA2700W50BatchW49P184to187
import MathProofs.SequentialCompactRiskA2700W50BatchW49P188to191
import MathProofs.SequentialCompactRiskA2700W50BatchW49P192to195
import MathProofs.SequentialCompactRiskA2700W50BatchW49P196to199

open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.Panel09
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem checked (k : Fin 10) (t : Bool) :
    let p : CompactRiskTimeW50 := (⟨9,by decide⟩,k,t)
    ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P180.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P181.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P182.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P183.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P184.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P185.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P186.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P187.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P188.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P189.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P190.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P191.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P192.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P193.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P194.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P195.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P196.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P197.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P198.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P199.checked
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.Panel09
