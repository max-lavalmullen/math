import MathProofs.SequentialLongHighStateW44BatchW49P360to363
import MathProofs.SequentialLongHighStateW44BatchW49P364to367
import MathProofs.SequentialLongHighStateW44BatchW49P368to371
import MathProofs.SequentialLongHighStateW44BatchW49P372to375
import MathProofs.SequentialLongHighStateW44BatchW49P376to379

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel18
open DyadicBox
set_option maxRecDepth 65536

theorem checked (k : Fin 10) (t : Bool) :
    let p : HighTimeW44 := (⟨18,by decide⟩,k,t)
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P360.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P361.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P362.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P363.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P364.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P365.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P366.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P367.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P368.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P369.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P370.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P371.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P372.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P373.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P374.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P375.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P376.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P377.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P378.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P379.cert
#print axioms checked
end MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel18
