import MathProofs.SequentialLongHighStateW44BatchW49P460to463
import MathProofs.SequentialLongHighStateW44BatchW49P464to467
import MathProofs.SequentialLongHighStateW44BatchW49P468to471
import MathProofs.SequentialLongHighStateW44BatchW49P472to475
import MathProofs.SequentialLongHighStateW44BatchW49P476to479

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel23
open DyadicBox
set_option maxRecDepth 65536

theorem checked (k : Fin 10) (t : Bool) :
    let p : HighTimeW44 := (⟨23,by decide⟩,k,t)
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P460.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P461.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P462.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P463.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P464.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P465.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P466.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P467.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P468.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P469.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P470.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P471.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P472.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P473.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P474.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P475.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P476.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P477.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P478.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P479.cert
#print axioms checked
end MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel23
