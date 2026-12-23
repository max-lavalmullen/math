import MathProofs.SequentialCompactRiskA1800W50BatchW49P300to303
import MathProofs.SequentialCompactRiskA1800W50BatchW49P304to307
import MathProofs.SequentialCompactRiskA1800W50BatchW49P308to311
import MathProofs.SequentialCompactRiskA1800W50BatchW49P312to315
import MathProofs.SequentialCompactRiskA1800W50BatchW49P316to319

open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.Panel15
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem checked (k : Fin 10) (t : Bool) :
    let p : CompactRiskTimeW50 := (⟨15,by decide⟩,k,t)
    ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P300.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P301.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P302.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P303.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P304.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P305.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P306.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P307.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P308.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P309.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P310.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P311.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P312.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P313.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P314.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P315.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P316.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P317.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P318.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P319.checked
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.Panel15
