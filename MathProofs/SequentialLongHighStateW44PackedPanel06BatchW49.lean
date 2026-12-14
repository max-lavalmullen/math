import MathProofs.SequentialLongHighStateW44BatchW49P120to123
import MathProofs.SequentialLongHighStateW44BatchW49P124to127
import MathProofs.SequentialLongHighStateW44BatchW49P128to131
import MathProofs.SequentialLongHighStateW44BatchW49P132to135
import MathProofs.SequentialLongHighStateW44BatchW49P136to139

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel06
open DyadicBox
set_option maxRecDepth 65536

theorem checked (k : Fin 10) (t : Bool) :
    let p : HighTimeW44 := (⟨6,by decide⟩,k,t)
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P120.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P121.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P122.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P123.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P124.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P125.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P126.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P127.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P128.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P129.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P130.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P131.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P132.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P133.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P134.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P135.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P136.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P137.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P138.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P139.cert
#print axioms checked
end MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel06
