import MathProofs.SequentialLongHighStateW44BatchW49P320to323
import MathProofs.SequentialLongHighStateW44BatchW49P324to327
import MathProofs.SequentialLongHighStateW44BatchW49P328to331
import MathProofs.SequentialLongHighStateW44BatchW49P332to335
import MathProofs.SequentialLongHighStateW44BatchW49P336to339

open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel16
open DyadicBox
set_option maxRecDepth 65536

theorem checked (k : Fin 10) (t : Bool) :
    let p : HighTimeW44 := (⟨16,by decide⟩,k,t)
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K
        ObsCacheN10W40.table p = some (row p) := by
  fin_cases k <;> cases t
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P320.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P321.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P322.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P323.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P324.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P325.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P326.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P327.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P328.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P329.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P330.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P331.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P332.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P333.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P334.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P335.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P336.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P337.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P338.cert
  · exact MathProofs.SequentialRobustLearning.LongHighStateW44.P339.cert
#print axioms checked
end MathProofs.SequentialRobustLearning.LongHighStateW44.PackedPanel16
