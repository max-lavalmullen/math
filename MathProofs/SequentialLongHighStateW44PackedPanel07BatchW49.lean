import MathProofs.SequentialLongHighStateW44BatchW49P140to143
import MathProofs.SequentialLongHighStateW44BatchW49P144to147
import MathProofs.SequentialLongHighStateW44BatchW49P148to151
import MathProofs.SequentialLongHighStateW44BatchW49P152to155
import MathProofs.SequentialLongHighStateW44BatchW49P156to159

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel07
open DyadicBox
set_option maxRecDepth 65536

theorem checked (k : Fin 10) (t : Bool) :
    let p : HighTimeW44 := (⟨7,by decide⟩,k,t)
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P140.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P141.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P142.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P143.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P144.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P145.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P146.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P147.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P148.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P149.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P150.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P151.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P152.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P153.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P154.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P155.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P156.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P157.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P158.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P159.cert
#print axioms checked
end MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel07
