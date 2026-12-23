import MathProofs.SequentialLongHighStateW44BatchW49P040to043
import MathProofs.SequentialLongHighStateW44BatchW49P044to047
import MathProofs.SequentialLongHighStateW44BatchW49P048to051
import MathProofs.SequentialLongHighStateW44BatchW49P052to055
import MathProofs.SequentialLongHighStateW44BatchW49P056to059

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel02
open DyadicBox
set_option maxRecDepth 65536

theorem checked (k : Fin 10) (t : Bool) :
    let p : HighTimeW44 := (⟨2,by decide⟩,k,t)
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P040.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P041.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P042.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P043.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P044.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P045.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P046.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P047.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P048.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P049.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P050.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P051.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P052.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P053.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P054.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P055.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P056.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P057.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P058.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P059.cert
#print axioms checked
end MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel02
