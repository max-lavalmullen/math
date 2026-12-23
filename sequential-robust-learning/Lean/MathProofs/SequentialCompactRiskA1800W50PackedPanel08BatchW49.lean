import MathProofs.SequentialCompactRiskA1800W50BatchW49P160to163
import MathProofs.SequentialCompactRiskA1800W50BatchW49P164to167
import MathProofs.SequentialCompactRiskA1800W50BatchW49P168to171
import MathProofs.SequentialCompactRiskA1800W50BatchW49P172to175
import MathProofs.SequentialCompactRiskA1800W50BatchW49P176to179

open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.Panel08
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem checked (k : Fin 10) (t : Bool) :
    let p : CompactRiskTimeW50 := (⟨8,by decide⟩,k,t)
    ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P160.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P161.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P162.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P163.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P164.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P165.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P166.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P167.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P168.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P169.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P170.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P171.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P172.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P173.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P174.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P175.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P176.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P177.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P178.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P179.checked
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.Panel08
