import MathProofs.SequentialCompactRiskA2700W50BatchW49P000to003
import MathProofs.SequentialCompactRiskA2700W50BatchW49P004to007
import MathProofs.SequentialCompactRiskA2700W50BatchW49P008to011
import MathProofs.SequentialCompactRiskA2700W50BatchW49P012to015
import MathProofs.SequentialCompactRiskA2700W50BatchW49P016to019

open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.Panel00
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem checked (k : Fin 10) (t : Bool) :
    let p : CompactRiskTimeW50 := (⟨0,by decide⟩,k,t)
    ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P000.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P001.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P002.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P003.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P004.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P005.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P006.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P007.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P008.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P009.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P010.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P011.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P012.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P013.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P014.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P015.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P016.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P017.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P018.checked
  · exact MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P019.checked
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.Panel00
