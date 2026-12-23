import MathProofs.SequentialLongHighStateW44BatchW49P420to423
import MathProofs.SequentialLongHighStateW44BatchW49P424to427
import MathProofs.SequentialLongHighStateW44BatchW49P428to431
import MathProofs.SequentialLongHighStateW44BatchW49P432to435
import MathProofs.SequentialLongHighStateW44BatchW49P436to439

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel21
open DyadicBox
set_option maxRecDepth 65536

theorem checked (k : Fin 10) (t : Bool) :
    let p : HighTimeW44 := (⟨21,by decide⟩,k,t)
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P420.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P421.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P422.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P423.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P424.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P425.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P426.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P427.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P428.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P429.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P430.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P431.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P432.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P433.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P434.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P435.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P436.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P437.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P438.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P439.cert
#print axioms checked
end MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel21
