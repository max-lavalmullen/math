import MathProofs.SequentialCompactRiskA1800W50BatchW49P220to223
import MathProofs.SequentialCompactRiskA1800W50BatchW49P224to227
import MathProofs.SequentialCompactRiskA1800W50BatchW49P228to231
import MathProofs.SequentialCompactRiskA1800W50BatchW49P232to235
import MathProofs.SequentialCompactRiskA1800W50BatchW49P236to239

open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.Panel11
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem checked (k : Fin 10) (t : Bool) :
    let p : CompactRiskTimeW50 := (⟨11,by decide⟩,k,t)
    ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P220.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P221.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P222.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P223.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P224.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P225.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P226.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P227.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P228.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P229.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P230.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P231.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P232.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P233.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P234.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P235.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P236.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P237.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P238.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P239.checked
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.Panel11
