import MathProofs.SequentialLongHighStateW44BatchW49P200to203
import MathProofs.SequentialLongHighStateW44BatchW49P204to207
import MathProofs.SequentialLongHighStateW44BatchW49P208to211
import MathProofs.SequentialLongHighStateW44BatchW49P212to215
import MathProofs.SequentialLongHighStateW44BatchW49P216to219

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel10
open DyadicBox
set_option maxRecDepth 65536

theorem checked (k : Fin 10) (t : Bool) :
    let p : HighTimeW44 := (⟨10,by decide⟩,k,t)
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P200.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P201.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P202.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P203.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P204.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P205.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P206.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P207.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P208.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P209.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P210.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P211.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P212.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P213.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P214.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P215.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P216.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P217.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P218.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P219.cert
#print axioms checked
end MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel10
