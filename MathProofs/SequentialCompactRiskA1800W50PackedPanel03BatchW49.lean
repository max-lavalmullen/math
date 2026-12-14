import MathProofs.SequentialCompactRiskA1800W50BatchW49P060to063
import MathProofs.SequentialCompactRiskA1800W50BatchW49P064to067
import MathProofs.SequentialCompactRiskA1800W50BatchW49P068to071
import MathProofs.SequentialCompactRiskA1800W50BatchW49P072to075
import MathProofs.SequentialCompactRiskA1800W50BatchW49P076to079

open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.Panel03
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem checked (k : Fin 10) (t : Bool) :
    let p : CompactRiskTimeW50 := (⟨3,by decide⟩,k,t)
    ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P060.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P061.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P062.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P063.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P064.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P065.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P066.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P067.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P068.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P069.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P070.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P071.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P072.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P073.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P074.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P075.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P076.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P077.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P078.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P079.checked
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.Panel03
