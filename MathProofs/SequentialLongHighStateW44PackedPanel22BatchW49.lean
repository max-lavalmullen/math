import MathProofs.SequentialLongHighStateW44BatchW49P440to443
import MathProofs.SequentialLongHighStateW44BatchW49P444to447
import MathProofs.SequentialLongHighStateW44BatchW49P448to451
import MathProofs.SequentialLongHighStateW44BatchW49P452to455
import MathProofs.SequentialLongHighStateW44BatchW49P456to459

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel22
open DyadicBox
set_option maxRecDepth 65536

theorem checked (k : Fin 10) (t : Bool) :
    let p : HighTimeW44 := (⟨22,by decide⟩,k,t)
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P440.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P441.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P442.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P443.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P444.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P445.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P446.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P447.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P448.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P449.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P450.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P451.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P452.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P453.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P454.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P455.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P456.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P457.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P458.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P459.cert
#print axioms checked
end MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel22
