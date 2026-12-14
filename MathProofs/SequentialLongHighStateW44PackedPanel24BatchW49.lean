import MathProofs.SequentialLongHighStateW44BatchW49P480to483
import MathProofs.SequentialLongHighStateW44BatchW49P484to487
import MathProofs.SequentialLongHighStateW44BatchW49P488to491
import MathProofs.SequentialLongHighStateW44BatchW49P492to495
import MathProofs.SequentialLongHighStateW44BatchW49P496to499

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel24
open DyadicBox
set_option maxRecDepth 65536

theorem checked (k : Fin 10) (t : Bool) :
    let p : HighTimeW44 := (⟨24,by decide⟩,k,t)
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P480.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P481.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P482.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P483.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P484.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P485.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P486.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P487.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P488.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P489.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P490.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P491.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P492.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P493.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P494.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P495.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P496.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P497.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P498.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P499.cert
#print axioms checked
end MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel24
