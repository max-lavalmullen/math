import MathProofs.SequentialCompactRiskA1800W50BatchW49P240to243
import MathProofs.SequentialCompactRiskA1800W50BatchW49P244to247
import MathProofs.SequentialCompactRiskA1800W50BatchW49P248to251
import MathProofs.SequentialCompactRiskA1800W50BatchW49P252to255
import MathProofs.SequentialCompactRiskA1800W50BatchW49P256to259

open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.Panel12
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem checked (k : Fin 10) (t : Bool) :
    let p : CompactRiskTimeW50 := (⟨12,by decide⟩,k,t)
    ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P240.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P241.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P242.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P243.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P244.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P245.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P246.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P247.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P248.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P249.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P250.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P251.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P252.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P253.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P254.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P255.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P256.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P257.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P258.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P259.checked
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.Panel12
