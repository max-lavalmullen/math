import MathProofs.SequentialCompactRiskA1800W50BatchW49P040to043
import MathProofs.SequentialCompactRiskA1800W50BatchW49P044to047
import MathProofs.SequentialCompactRiskA1800W50BatchW49P048to051
import MathProofs.SequentialCompactRiskA1800W50BatchW49P052to055
import MathProofs.SequentialCompactRiskA1800W50BatchW49P056to059

open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.Panel02
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem checked (k : Fin 10) (t : Bool) :
    let p : CompactRiskTimeW50 := (⟨2,by decide⟩,k,t)
    ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P040.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P041.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P042.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P043.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P044.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P045.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P046.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P047.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P048.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P049.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P050.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P051.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P052.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P053.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P054.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P055.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P056.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P057.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P058.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P059.checked
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.Panel02
